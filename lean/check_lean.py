#!/usr/bin/env python3
"""Rebuild the published M7 proof modules and audit their recursive axioms."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager
from dataclasses import dataclass
import fcntl
from hashlib import sha256
from heapq import heapify, heappop, heappush
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter


ROOTED_COMMIT = "0c89908d62a924ba25f096476c2287e659ab6002"
MATHLIB_COMMIT = "5ed2965256430c3649e86755f9576b54eca72435"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LOCAL_IMPORT = re.compile(r"^(?:(?:public|meta) )*import (?:all )?(M7\w*\.\w+)$", re.M)
REPORT = re.compile(
    r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.M,
)
INDEX_LEAN = """import Lean

open Lean

def main (args : List String) : IO Unit := do
  let targetsFile :: files := args | throw (IO.userError "missing declaration list")
  let targets ← IO.FS.lines targetsFile
  let keys : Std.HashSet String := Std.HashSet.ofList targets.toList
  for (file, index) in files.zipIdx do
    let (data, _) ← readModuleData file
    for name in data.constNames do
      let rendered := name.toString
      if keys.contains rendered then
        IO.println s!"{index}\\t{rendered}"
"""


@dataclass(frozen=True)
class Module:
    package: Path
    source: Path
    relative: Path
    imports: frozenset[str]


@dataclass(frozen=True)
class Audit:
    kind: str
    name: str
    namespaces: tuple[str, ...]

    def candidates(self):
        yield self.name
        for namespace in self.namespaces:
            yield f"{namespace}.{self.name}"


class ProcessFailure(RuntimeError):
    def __init__(self, argv, result):
        self.output = result.stdout
        self.status = result.returncode
        super().__init__(f"{argv[-1]} exited with status {self.status}")

    def memory_limited(self):
        return self.status in {-9, 137} or any(
            phrase in self.output.lower()
            for phrase in (
                "out of memory", "maximum memory", "memory limit",
                "lean::memory_exception", "excessive memory consumption",
            )
        )


def command(argv, env=None):
    result = subprocess.run(
        argv, env=env, check=False, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    if result.returncode:
        raise ProcessFailure(argv, result)
    return result.stdout


def verify_toolchain(dependencies):
    for repository, revision in (
        (dependencies, ROOTED_COMMIT),
        (dependencies / ".lake/packages/mathlib", MATHLIB_COMMIT),
    ):
        actual = command(["git", "-C", repository, "rev-parse", "HEAD"]).strip()
        if actual != revision:
            raise RuntimeError(f"{repository}: expected {revision}, found {actual}")
        print(f"{repository.name} {actual}", flush=True)
    lake = dependencies / "scripts/lake.sh"
    version = command([lake, "env", "lean", "--version"]).strip()
    if not version.startswith("Lean (version 4.34.0,"):
        raise RuntimeError(f"unexpected toolchain: {version}")
    print(version, flush=True)
    return lake, version


def read_audits(path):
    active_namespaces = []
    audits = []
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = line.strip()
        if not line or line.startswith(("import ", "--")):
            continue
        if line.startswith("/-") and line.endswith("-/"):
            continue
        if line.startswith("open ") and re.fullmatch(r"[\w.]+", line[5:]):
            active_namespaces.append(line[5:])
            continue
        found = re.fullmatch(r"(#check|#print axioms) (\S+)", line)
        if found:
            audits.append(Audit(found[1], found[2], tuple(active_namespaces)))
        else:
            raise RuntimeError(f"{path}:{number}: unsupported audit syntax: {line}")
    if not audits:
        raise RuntimeError(f"{path}: empty audit")
    return audits


def collect_sources(packages):
    modules = {}
    audits = {}
    tokens = ("sorry", "admit", "axiom", "native_decide", "unsafe")
    prohibited = re.compile(r"\b(" + "|".join(tokens) + r")\b")
    for package in packages:
        audit = package / "Audit.lean"
        if not audit.is_file():
            raise RuntimeError(f"missing {audit}")
        audits[package] = read_audits(audit)
        sources = sorted(package.glob("M7*/*.lean"))
        if not sources:
            raise RuntimeError(f"no proof modules in {package}")
        print(f"Scanning sources in {package.name} ({len(sources):,} modules)", flush=True)
        for source in [audit, *sources]:
            contents = source.read_text(encoding="utf-8")
            if any(token in contents for token in tokens) and (found := prohibited.search(contents)):
                raise RuntimeError(f"{source}: unexpected token {found[0]}")
            if source == audit:
                continue
            relative = source.relative_to(package)
            name = ".".join(relative.with_suffix("").parts)
            if name in modules:
                raise RuntimeError(f"duplicate module: {name}")
            modules[name] = Module(package, source, relative, frozenset(LOCAL_IMPORT.findall(contents)))
    for name, module in modules.items():
        if missing := sorted(dep for dep in module.imports if dep not in modules):
            raise RuntimeError(f"{name}: missing local modules {missing}")
    return modules, audits


def check_module(module, build, lean, env):
    output = (build / module.relative).with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    options = ["-DwarningAsError=true"]
    if module.package.name == "PHY050_M7_57_Lean":
        # The generated finite splits use the same sequencing for one and many goals.
        options.append("-Dlinter.unnecessarySeqFocus=false")
    return command([
        *lean, *options, f"--root={module.package}",
        "-o", output, module.source,
    ], env)


def object_path(build, module):
    return (build / module.relative).with_suffix(".olean")


def digest_file(path):
    with path.open("rb") as source:
        digest = sha256()
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
        return digest.hexdigest()


@contextmanager
def saved_build(state, toolchain):
    state.mkdir(parents=True, exist_ok=True)
    with (state / "build.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise RuntimeError(f"a verifier is already using {state}") from error
        build = state / "objects"
        build.mkdir(exist_ok=True)
        journal = state / "verified.json"
        log = state / "verified-modules.jsonl"
        if journal.exists():
            saved = json.loads(journal.read_text(encoding="utf-8"))
            if saved.get("toolchain") != toolchain:
                raise RuntimeError(f"{state} was created with a different verifier or dependency checkout")
            entries = saved["modules"]
        else:
            if any(build.iterdir()) or log.exists():
                raise RuntimeError(f"{state} contains proof objects without a verification journal")
            entries = {}
            temporary = state / "verified.json.tmp"
            temporary.write_text(
                json.dumps({"toolchain": toolchain, "modules": entries}) + "\n", encoding="utf-8",
            )
            temporary.replace(journal)

        with log.open("a+b") as history:
            history.seek(0)
            while True:
                start = history.tell()
                line = history.readline()
                if not line:
                    break
                if not line.endswith(b"\n"):
                    # An interrupted write can only invalidate the last record.
                    history.truncate(start)
                    break
                name, entry = json.loads(line)
                entries[name] = entry

            def save(name):
                history.write(json.dumps([name, entries[name]]).encode("utf-8") + b"\n")
                history.flush()

            yield build, entries, save


def memory_aware_slots(jobs, memory_mib):
    """Allow a second worker on this Mac while memory pressure remains low."""
    def read(argv):
        return subprocess.run(argv, check=True, capture_output=True, text=True, timeout=3).stdout

    if sys.platform != "darwin" or jobs == 1 or memory_mib is None or memory_mib > 4096:
        return lambda: 1
    try:
        if int(read(["/usr/sbin/sysctl", "-n", "hw.memsize"])) < 24 * 1024**3:
            return lambda: 1
    except (OSError, ValueError, subprocess.SubprocessError):
        return lambda: 1

    last = float("-inf")
    slots = None

    def current():
        nonlocal last, slots
        now = perf_counter()
        if now - last >= 10:
            try:
                output = read(["/usr/bin/memory_pressure", "-Q"])
                pressure = re.search(r"System-wide memory free percentage: (\d+)%", output)
                available = 2 if pressure and int(pressure[1]) >= 65 else 1
            except (OSError, subprocess.SubprocessError):
                available = 1
            if available != slots:
                print(f"Memory-aware Lean worker limit: {available}", flush=True)
                slots = available
            last = now
        return slots

    return current


def build_modules(modules, build, lean, env, jobs, entries=None, save=None, slots=None):
    remaining = {name: len(module.imports) for name, module in modules.items()}
    dependents = defaultdict(list)
    for name, module in modules.items():
        for parent in module.imports:
            dependents[parent].append(name)
    ready = [name for name, count in remaining.items() if count == 0]
    heapify(ready)
    completed = {}
    running = {}
    reused = 0

    def finish(name, artifact):
        completed[name] = artifact
        for child in dependents[name]:
            remaining[child] -= 1
            if remaining[child] == 0:
                heappush(ready, child)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(completed) < len(modules):
            while ready and len(running) < (slots() if slots is not None else jobs):
                name = heappop(ready)
                module = modules[name]
                source_digest = digest_file(module.source)
                fingerprint = sha256(json.dumps([
                    source_digest, sorted((dep, completed[dep]) for dep in module.imports),
                ]).encode()).hexdigest()
                output = object_path(build, module)
                if entries is not None:
                    entry = entries.get(name, {})
                    if (entry.get("fingerprint") == fingerprint and output.is_file()
                            and entry.get("object") == digest_file(output)):
                        finish(name, entry["object"])
                        reused += 1
                        print(f"Resuming {name} from the verified build state", flush=True)
                        continue
                print(f"Checking {name} sha256={source_digest}", flush=True)
                started = perf_counter()
                running[pool.submit(check_module, module, build, lean, env)] = (name, fingerprint, source_digest, started)
            if not running:
                if len(completed) == len(modules):
                    break
                cycle = sorted(remaining.keys() - completed.keys())
                raise RuntimeError(f"local import cycle across {cycle[:20]}")
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for job in sorted(done, key=lambda item: running[item][0]):
                name, fingerprint, source_digest, started = running.pop(job)
                result = job.result()
                if result:
                    print(result, end="", flush=True)
                if digest_file(modules[name].source) != source_digest:
                    raise RuntimeError(f"{modules[name].source} changed during its build")
                artifact = digest_file(object_path(build, modules[name]))
                if entries is not None:
                    entries[name] = {"fingerprint": fingerprint, "object": artifact}
                    save(name)
                finish(name, artifact)
                print(f"Checked {name} in {perf_counter() - started:.1f}s", flush=True)
    return reused


def link_verified_cache(modules, build, cache):
    for module in modules.values():
        cached_source = cache / module.relative
        cached_object = cached_source.with_suffix(".olean")
        if (cached_source.read_bytes() != module.source.read_bytes()
                or cached_object.stat().st_mtime_ns < cached_source.stat().st_mtime_ns):
            raise RuntimeError(f"stale or different cache source: {cached_source}")
        output = (build / module.relative).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        output.symlink_to(cached_object)
    print("Audit replay using the supplied local object cache", flush=True)


def declaration_owners(modules, audits, build, scratch, lean, env):
    index = scratch / "DeclarationIndex.lean"
    index.write_text(INDEX_LEAN, encoding="utf-8")
    targets = scratch / "declarations.txt"
    names = {name for release in audits.values() for audit in release for name in audit.candidates()}
    targets.write_text("\n".join(sorted(names)) + "\n", encoding="utf-8")
    owners = {}
    paths = [(name, (build / module.relative).with_suffix(".olean")) for name, module in modules.items()]
    def index_batch(batch):
        try:
            result = command([*lean, "--run", index, targets, *(path for _, path in batch)], env)
        except ProcessFailure as error:
            if not error.memory_limited() or len(batch) < 2:
                raise
            midpoint = len(batch) // 2
            index_batch(batch[:midpoint])
            index_batch(batch[midpoint:])
            return
        for line in result.splitlines():
            position, name = line.split("\t", 1)
            owner = batch[int(position)][0]
            if name in owners:
                raise RuntimeError(f"duplicate declaration {name}: {owners[name]} and {owner}")
            owners[name] = owner

    for offset in range(0, len(paths), 256):
        index_batch(paths[offset:offset + 256])
    return owners


def split_audits(audits, owners, chunk_size, import_limit):
    batch = []
    imports = set()
    for audit in audits:
        matches = [name for name in dict.fromkeys(audit.candidates()) if name in owners]
        if len(matches) != 1:
            raise RuntimeError(f"audit declaration {audit.name}: found {matches}")
        name = matches[0]
        owner = owners[name]
        if len(batch) == chunk_size or (owner not in imports and len(imports) == import_limit):
            yield batch
            batch, imports = [], set()
        imports.add(owner)
        batch.append((owner, audit.kind, name))
    if batch:
        yield batch


def run_audit_batch(label, entries, scratch, lean, env):
    path = scratch / "AuditBatch.lean"
    imports = sorted({owner for owner, _, _ in entries})
    lines = [*(f"import {name}" for name in imports), ""]
    lines.extend(f"{kind} {name}" for _, kind, name in entries)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    expected = Counter(name for _, kind, name in entries if kind == "#print axioms")
    print(
        f"Auditing {label}: {len(imports)} direct imports, {len(entries)} declarations",
        flush=True,
    )
    try:
        result = command([*lean, "-DwarningAsError=true", f"--root={scratch}", path], env)
    except ProcessFailure as failure:
        if len(entries) == 1 or not failure.memory_limited():
            raise
        middle = len(entries) // 2
        print(f"Retrying {label} as two smaller batches after a memory failure", flush=True)
        return (
            run_audit_batch(f"{label}.1", entries[:middle], scratch, lean, env)
            + run_audit_batch(f"{label}.2", entries[middle:], scratch, lean, env)
        )
    print(result, end="", flush=True)
    actual = REPORT.findall(result)
    if Counter(name for name, _ in actual) != expected:
        raise RuntimeError(f"{label}: missing or extra axiom reports")
    for name, dependencies in actual:
        extra = {item.strip() for item in dependencies.split(",") if item.strip()} - STANDARD_AXIOMS
        if extra:
            raise RuntimeError(f"{name}: unexpected recursive dependencies {sorted(extra)}")
    return len(actual)


def run_audits(audits, owners, scratch, lean, env, chunk_size, import_limit):
    total = 0
    for package, declarations in audits.items():
        for number, entries in enumerate(
            split_audits(declarations, owners, chunk_size, import_limit), 1,
        ):
            label = f"{package.name} batch {number}"
            total += run_audit_batch(label, entries, scratch, lean, env)
    return total


def positive_int(value):
    number = int(value)
    if number <= 0:
        raise argparse.ArgumentTypeError("must be a positive integer")
    return number


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dependencies", type=Path, help="built kastoryano-lean checkout")
    parser.add_argument("--packages", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--through", type=positive_int, required=True, help="last package M7-N to verify")
    parser.add_argument("--jobs", type=positive_int, default=1, help="simultaneous proof builds (default 1)")
    parser.add_argument("--memory-aware", action="store_true", help="gate a second worker on macOS memory pressure")
    parser.add_argument("--memory-mib", type=positive_int, help="optional Lean memory cap per process")
    parser.add_argument("--audit-chunk", type=positive_int, default=24, help="declarations per audit process")
    parser.add_argument("--audit-imports", type=positive_int, default=3, help="direct imports per audit process")
    parser.add_argument("--build-state", type=Path, help="keep freshly verified proof objects and resume after interruption")
    parser.add_argument("--proofs-only", action="store_true", help="check proof modules and defer recursive axiom audit")
    parser.add_argument("--audit-cache", type=Path, help="replay against already verified local objects, without a clean build")
    parser.add_argument("--audit-release", type=positive_int, help="with --audit-cache, audit only one package")
    args = parser.parse_args()
    if args.through < 40:
        parser.error("--through must be at least 40")
    if args.audit_release and (not args.audit_cache or not 40 <= args.audit_release <= args.through):
        parser.error("--audit-release requires --audit-cache and must be in the selected range")
    if args.build_state and args.audit_cache:
        parser.error("--build-state cannot be combined with --audit-cache")
    if args.proofs_only and args.audit_cache:
        parser.error("--proofs-only cannot be combined with --audit-cache")
    packages = [args.packages.resolve() / f"PHY050_M7_{n}_Lean" for n in range(40, args.through + 1)]
    modules, audits = collect_sources(packages)
    if args.audit_release:
        target = packages[args.audit_release - 40]
        audits = {target: audits[target]}
    dependencies = args.dependencies.resolve()
    lake, version = verify_toolchain(dependencies)
    lean = [lake, "env", "lean", "-j1"]
    if args.memory_mib:
        lean.append(f"--memory={args.memory_mib}")
    def verify(build, scratch, entries=None, save=None):
        env = {**os.environ, "LEAN_PATH": str(build)}
        reused = 0
        if args.audit_cache:
            link_verified_cache(modules, build, args.audit_cache.resolve())
        else:
            print(f"Verifying {len(modules)} M7 proof modules with at most {args.jobs} concurrent builds", flush=True)
            slots = memory_aware_slots(args.jobs, args.memory_mib) if args.memory_aware else None
            reused = build_modules(modules, build, lean, env, args.jobs, entries, save, slots)
        if args.proofs_only:
            return 0, reused
        owners = declaration_owners(modules, audits, build, scratch, lean, env)
        total = run_audits(audits, owners, scratch, lean, env, args.audit_chunk, args.audit_imports)
        return total, reused

    with TemporaryDirectory(prefix="phy050-m7-") as directory:
        scratch = Path(directory)
        if args.build_state:
            toolchain = [1, str(dependencies), ROOTED_COMMIT, MATHLIB_COMMIT, version]
            with saved_build(args.build_state.resolve(), toolchain) as (build, entries, save):
                total, reused = verify(build, scratch, entries, save)
        else:
            build = scratch / "objects"
            build.mkdir()
            total, reused = verify(build, scratch)
    if args.proofs_only:
        print(f"PASS local proof check: {len(modules)} modules ({reused} reused), recursive audit deferred")
        return
    mode = "cached audit replay" if args.audit_cache else "clean build"
    if reused:
        mode = f"resumed clean build ({reused} verified objects reused)"
    print(f"PASS {mode}: {len(modules)} proof modules, {total} recursive axiom reports, standard axioms only")


if __name__ == "__main__":
    try:
        main()
    except ProcessFailure as error:
        print(error.output, end="", flush=True)
        sys.exit(f"FAIL: {error}")
    except (OSError, RuntimeError, ValueError) as error:
        sys.exit(f"FAIL: {error}")
