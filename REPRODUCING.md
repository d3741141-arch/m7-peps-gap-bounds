# Reproducing the M7 calculations

The working directory is the repository root. Numerical checks were replayed on arm64 macOS with Python 3.12.14, SymPy 1.14.0, NumPy 2.3.5, SciPy 1.18.1 and Apple Clang 21. Python assertions must be enabled.

## Exact spin and recursion arithmetic

```sh
mkdir -p replay
cp checks/independent_checks.py replay/
python3 replay/independent_checks.py > replay/arithmetic.log
cmp replay/independent_arithmetic.json evidence/independent_arithmetic.json
python3 checks/m7_38_named_peps.py
python3 checks/m7_36_boundary.py
python3 checks/m7_38_aklt_checks.py
```

The independent construction gives rank 7 for the two-site spin-3 projector. Its matrix in the monomial basis has denominator lcm 20. The script checks the first 20 recursion scales and yields 81/26843545600 for the lower bound on the retained fraction of the seed, 243/102400 for the square recursion and 3/20 for the conditional torus multiplier. The final diagnostic enumerates 1,636 heaps through order six and 36 aligned cuts. These are finite checks.

## Ring certificates used in Appendix A

```sh
mkdir -p replay
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 checks/core/PHY050_M7_09_check.py --verify > replay/ring.log
c++ -O3 -std=c++17 -shared -fPIC -pthread checks/m7_36_gram.cpp -o replay/rounding.so
python3 checks/m7_37_bridge.py --source checks/core --witness checks/m7_37_bridge.npz \
  --rounding-lib replay/rounding.so --verify > replay/two-ring.log
```

The isolated six-site ring check passes in all ten magnetization sectors and gives a gap above 31/100 using its ground-space dimension. The weighted two-ring verifier reports a gap above 239/10000, including a 924-dimensional central sector with 252 negative directions. It uses integer inertia certificates with explicit binary64 error bounds. The triangle input and the two distance-angle inputs of Appendix A await full replay. [Ring output](evidence/ring-local.log) · [Two-ring output](evidence/two-ring-local.log)

## Lean sources and scope of the audit

The archive contains 522 project proof modules and 13 audit entry points from M7-40 through M7-52. The four highlighted files are direct copies of archived modules. Their declarations are entry points for the two main theorems and selected infinite-volume limits.

| Declaration | Source |
| --- | --- |
| `potts_periodic_gap` and `clock_periodic_gap` | [Periodic models](lean/NamedModels.lean) |
| `kastoryano_rectangle_gap` | [Boundary-response bound for rectangles](lean/KastoryanoRectangles.lean) |
| `honeycomb_sun_open_strict_gap` and `honeycomb_sun_gns_strict_gap` | [Open AKLT and selected GNS limit](lean/HoneycombSunFinal.lean) |
| `potts_gns_gap_with_limit` and `clock_gns_gap_with_limit` | [Square-lattice GNS limits](lean/SquareGNSLimit.lean) |

Prepare Git, Python 3 and elan. The pinned RootedKP checkout selects Lean 4.34.0 and mathlib commit `5ed2965256430c3649e86755f9576b54eca72435`. The upstream setup retrieves its pinned dependencies and mathlib cache. [Upstream RootedKP source and license](https://github.com/kastoryano/aklt-lean-certificate/tree/0c89908d62a924ba25f096476c2287e659ab6002)

```sh
mkdir -p replay
python3 -m zipfile -e lean/sources.zip replay/stages
(cd replay/stages && shasum -a 256 -c SHA256SUMS)
git clone https://github.com/kastoryano/aklt-lean-certificate.git replay/RootedKP
git -C replay/RootedKP checkout --detach 0c89908d62a924ba25f096476c2287e659ab6002
(cd replay/RootedKP && ./scripts/setup.sh && ./scripts/check.sh)
python3 lean/check_lean.py replay/RootedKP --packages replay/stages \
  --through 52 --jobs 1 --memory-mib 4096 --audit-imports 2
```

The final command starts from fresh project objects and audits recursive axiom dependencies. It is provided for independent replay. The existing stage logs record incremental checks, including reuse of previously built project objects. They do not certify a clean end-to-end build. The periodic estimate in the paper is a conditional lemma. [Stage 51](evidence/M7-51-incremental.log) · [Stage 52](evidence/M7-52-incremental.log)

## Paper and file integrity

The PDF was built from the single English LaTeX file with Tectonic. Run `tectonic paper/manuscript.tex` to typeset it. From the repository root, `shasum -a 256 -c SHA256SUMS` verifies all distributed files. On systems using GNU coreutils the equivalent command is `sha256sum -c SHA256SUMS`.
