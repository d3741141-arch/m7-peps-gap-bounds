"""Independent exact checks for the 2026-12-02 M7 reassessment.

This is a finite algebra/arithmetic check, not a proof of the full PEPS theorem.
It constructs the spin projector from angular momentum rather than importing
the manuscript's binomial matrix. Requires sympy. Does not use Lean.
"""
from fractions import Fraction as F
from math import comb, lcm
from pathlib import Path
import json
import sympy as s

j = s.Rational(3, 2)
Sz = s.diag(j, j - 1, j - 2, j - 3)
Sp = s.zeros(4)
for col in range(1, 4):
    m = j - col
    Sp[col - 1, col] = s.sqrt((j - m) * (j + m + 1))
Sm = Sp.T
Sx, Sy = (Sp + Sm) / 2, (Sp - Sm) / (2 * s.I)
C = s.zeros(16)
for a in (Sx, Sy, Sz):
    v = s.kronecker_product(a, s.eye(4)) + s.kronecker_product(s.eye(4), a)
    C += v * v
P = s.simplify(C * (C - 2 * s.eye(16)) * (C - 6 * s.eye(16)) / 720)
assert P * P == P and P.H == P and s.trace(P) == 7
D = s.diag(*[1 / s.sqrt(comb(3, r) * comb(3, t)) for r in range(4) for t in range(4)])
M = s.simplify(D.inv() * P * D)
assert all(x.is_Rational for x in M)
den = lcm(*[int(s.denom(x)) for x in M])
assert den == 20
metric = D.H * D
assert M.T * metric == metric * M
for r in range(4):
    for t in range(4):
        for u in range(4):
            for v in range(4):
                expected = F(comb(3, r) * comb(3, t), comb(6, r + t)) if r + t == u + v else F(0)
                assert M[4 * r + t, 4 * u + v] == s.Rational(expected.numerator, expected.denominator)

N = 2 * (31000 + 405) ** 2
assert N == 1972548050 and 30 * N < 2**36
p = (F(9, 10) * F(1, 2)**10 * F(1, 2)**4)**2
assert p > F(1, 2**29)
L, rows = 31000, []
for n in range(1, 21):
    k = 1 if n <= 10 else (2 + (n - 11) // 4)**2
    W = 2000 * (13 + n)
    DD = k * (W + 500)
    U = min((4 * L) // 3, 2 * L - DD)
    assert L < U and U + DD <= 2 * L
    if n >= 17:
        assert 3 * DD <= 2 * L
    rows.append(dict(level=n, L_prev=L, L=U, s=k, width=W, D=DD))
    L = U
d1 = 31405 * F(4, 3) * F(3, 8)**14
assert d1 < F(1, 20)
assert F(9, 4) * F(68500, 60500) < F(13, 10)**4
square = F(3, 4) * (F(9, 10) * F(1, 2)**4)**2
assert square == F(243, 102400)
torus = 1 - 2 * (1 - F(3, 4)) - 4 * F(13, 200) - 2 * F(9, 200)
assert torus == F(3, 20)
assert F(239, 10000) * torus == F(717, 200000)
out = {
    "spin32_pair_projection": {
        "method": "angular momentum total-J polynomial, converted to monomial basis",
        "idempotent": True, "self_adjoint_in_physical_basis": True,
        "rank": 7, "monomial_denominator_lcm": den, "weighted_hermiticity": True,
    },
    "N": N, "thirtyN": 30 * N, "seed_retention": str(p),
    "first_error": str(d1), "square_recursion_gap": str(square),
    "torus_multiplier": str(torus), "torus_conditional_gap": str(F(239, 10000) * torus),
    "scales": rows,
}
Path(__file__).with_name("independent_arithmetic.json").write_text(json.dumps(out, indent=2) + "\n")
print(json.dumps(out, indent=2))
