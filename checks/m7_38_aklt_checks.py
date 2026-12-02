"""Exact diagnostics for the AKLT operator reduction and regional geometry."""

from collections import Counter
from itertools import combinations, product
from math import comb


def check_spin_identities():
    from sympy import I, Matrix, Rational, diag, eye, integrate, kronecker_product, sqrt, symbols, zeros

    pauli = (Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), diag(1, -1))
    sym3 = zeros(8)
    for k in range(4):
        v = Matrix([int(bits.bit_count() == k) for bits in range(8)])
        sym3 += v * v.T / comb(3, k)
    routing = eye(8) / 2
    for u, v in combinations(range(3), 2):
        for s in pauli:
            routing += kronecker_product(*(s if i in (u, v) else eye(2) for i in range(3))) / 6
    assert routing == sym3

    triplet = Matrix([[1, 0, 0], [0, 1 / sqrt(2), 0], [0, 1 / sqrt(2), 0], [0, 0, 1]])
    spin = tuple(triplet.H * kronecker_product(p, eye(2)) * triplet for p in pauli)
    assert all(
        s == triplet.H * kronecker_product(eye(2), p) * triplet
        for s, p in zip(spin, pauli)
    )
    restriction = kronecker_product(eye(2), triplet)
    expected = 2 * eye(6) / 3
    for s, p in zip(spin, pauli):
        expected += kronecker_product(p, s) / 3
    assert restriction.H * sym3 * restriction == expected
    pair = sum((kronecker_product(s, s) for s in spin), zeros(9))
    assert pair.eigenvals() == {-2: 1, -1: 3, 1: 5}
    x = symbols("x", real=True)
    probabilities = ((1 + x) ** 2 / 4, (1 - x * x) / 2, (1 - x) ** 2 / 4)
    moments = [3 * integrate(x * f / 2, (x, -1, 1)) for f in probabilities]
    assert moments == [Rational(1, 2), 0, Rational(-1, 2)]
    print("Exact core routing, spin-one leaf restriction, pair eigenvalues and coherent moment")


def check_heaps():
    # An incompatibility graph with disjoint pairs and repeated labels.
    names = tuple(range(4))
    marks = (2, 0, 1, 0)
    limit = 6

    def incompatible(a, b):
        return abs(a - b) <= 1

    def minima(word):
        return tuple(
            i for i, x in enumerate(word)
            if not any(incompatible(x, y) for y in word[:i])
        )

    def canonical(word):
        out = []
        while word:
            i = min(minima(word), key=lambda k: word[k])
            out.append(word[i])
            word = word[:i] + word[i + 1:]
        return tuple(out)

    cliques = [
        p for n in range(len(names) + 1) for p in combinations(names, n)
        if not any(incompatible(a, b) for a, b in combinations(p, 2))
    ]
    heaps = [{canonical(word) for word in product(names, repeat=n)} for n in range(limit + 1)]
    inverse_product = Counter()
    response = Counter()
    for clique in cliques:
        for n in range(limit + 1 - len(clique)):
            for heap in heaps[n]:
                key = canonical(clique + heap)
                inverse_product[key] += (-1) ** n
                response[key] += (-1) ** n * sum(marks[a] for a in clique)
    for level in heaps:
        for heap in level:
            assert inverse_product[heap] == int(not heap)
            roots = minima(heap)
            expected = 0
            if len(roots) == 1:
                expected = (-1) ** (len(heap) - 1) * marks[heap[roots[0]]]
            assert response[heap] == expected
    print(f"Heap checks through order {limit}: {sum(map(len, heaps))} distinct heaps")


def incident_faces(vertex):
    kind, q, r = vertex
    if kind == 0:
        return ((q, r), (q + 1, r), (q, r + 1))
    return ((q + 1, r), (q, r + 1), (q + 1, r + 1))


def region(x0, x1, y0, y1, halo):
    def core(vertex):
        return any(
            x0 - halo <= q <= x1 + halo and y0 - halo <= r <= y1 + halo
            and x0 + y0 - halo <= q + r <= x1 + y1 + halo
            for q, r in incident_faces(vertex)
        )

    edges = set()
    for q, r in product(range(x0 - halo - 3, x1 + halo + 4), range(y0 - halo - 3, y1 + halo + 4)):
        vertex = (0, q, r)
        for neighbor in ((1, q, r), (1, q - 1, r), (1, q, r - 1)):
            if core(vertex) or core(neighbor):
                edges.add((vertex, neighbor))
    degree = Counter(vertex for edge in edges for vertex in edge)
    assert all(k in (1, 3) for k in degree.values())
    attachment = Counter(
        w if degree[v] == 1 else v for v, w in edges if degree[v] == 1 or degree[w] == 1
    )
    assert all(k == 1 for k in attachment.values())
    assert all(core(v) == (degree[v] == 3) for v in degree)
    return edges


def check_geometry():
    def axis(vertex):
        return 3 * vertex[1] + vertex[0] + 1  # Three times the longitudinal coordinate.

    total = 0
    horizontal_intervals = ((-8, -4, 4, 11), (-6, -1, 1, 9), (-9, -5, 3, 8))
    for halo in (0, 1, 3, 8):
        for (a, u, v, b), y_max in product(horizontal_intervals, (0, 3, 11)):
            left = region(a, v, -2, y_max, halo)
            right = region(u, b, -2, y_max, halo)
            middle = region(u, v, -2, y_max, halo)
            whole = region(a, b, -2, y_max, halo)
            assert left | right == whole and left & right == middle
            assert all(axis(p) <= 3 * (u + 1) for e in left - middle for p in e)
            assert all(axis(p) >= 3 * (v - 1) for e in right - middle for p in e)
            assert all(
                not 3 * (u + 1) < axis(p) < 3 * (v - 1) for e in whole - middle for p in e
            )
            anchor = 3 * (u + v) // 2
            cuts = [
                {(p, q) for p, q in edges if (axis(p) - anchor) * (axis(q) - anchor) < 0}
                for edges in (left, right, middle, whole)
            ]
            assert all(cut == cuts[0] for cut in cuts)
            assert len(cuts[0]) <= y_max + 2 + 2 * halo + 5
            total += 1
    print(f"Exact regional diagnostics: {total} aligned cuts, shared stars and cut counts")


if __name__ == "__main__":
    check_spin_identities()
    check_heaps()
    check_geometry()
