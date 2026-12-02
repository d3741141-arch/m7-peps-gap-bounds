"""Exact finite diagnostics and recursion for edge-label Potts and clock PEPS."""

from fractions import Fraction as F
from itertools import product


def matrix_product_left(vector, columns):
    for column in columns:
        vector = [sum(x * y for x, y in zip(vector, line)) for line in zip(*column)]
    return vector


def matrix_product_right(vector, columns):
    for column in reversed(columns):
        vector = [sum(x * y for x, y in zip(vector, line)) for line in column]
    return vector


class Strip:
    def __init__(self, dimension, rows, pair):
        self.q = dimension
        self.rows = rows
        self.pair = pair
        self.labels = tuple(product(range(dimension), repeat=rows))
        self.index = {value: i for i, value in enumerate(self.labels)}
        self.vertical = tuple(product(range(dimension), repeat=rows - 1))
        self.cache = {}

    def column(self, top, bottom):
        key = top, bottom
        if key not in self.cache:
            matrix = []
            for left in self.labels:
                row = []
                for right in self.labels:
                    total = 0
                    for bonds in self.vertical:
                        labels = (bottom, *bonds, top)
                        weight = 1
                        for i in range(self.rows):
                            legs = (left[i], right[i], labels[i], labels[i + 1])
                            for u in range(4):
                                for v in range(u + 1, 4):
                                    weight *= self.pair[legs[u]][legs[v]]
                        total += weight
                    row.append(total)
                matrix.append(row)
            self.cache[key] = matrix
        return self.cache[key]

    def pin(self, labels):
        return [int(i == self.index[labels]) for i in range(len(self.labels))]

    def response(self, x0, x1, left_pin, right_pin, top, bottom, t):
        left = matrix_product_left(
            self.pin(left_pin), [self.column(top[x], bottom[x]) for x in range(x0, 1)]
        )
        right = matrix_product_right(
            self.pin(right_pin), [self.column(top[x], bottom[x]) for x in range(1, x1 + 1)]
        )
        z = F(0)
        z_dot = F(0)
        z_removed = [F(0) for _ in range(self.rows)]
        z_matched = [F(0) for _ in range(self.rows)]
        for i, a in enumerate(self.labels):
            for j, b in enumerate(self.labels):
                slopes = [(self.q if x == y else 0) - 1 for x, y in zip(a, b)]
                full, derivative = F(1), F(0)
                for slope in slopes:
                    factor = 1 + t * slope
                    derivative = derivative * factor + full * slope
                    full *= factor
                scale = left[i] * right[j]
                z += scale * full
                z_dot += scale * derivative
                for mark in range(self.rows):
                    subtotal = F(scale)
                    for k, slope in enumerate(slopes):
                        if k != mark:
                            subtotal *= 1 + t * slope
                    z_removed[mark] += subtotal
                    z_matched[mark] += subtotal * (slopes[mark] + 1)
        assert z > 0 and all(x > 0 for x in z_removed)
        ratios = [x / y for x, y in zip(z_matched, z_removed)]
        assert all(F(1, 2) <= s <= 2 for s in ratios)
        assert z_dot / z == sum((s - 1) / (1 - t + t * s) for s in ratios)
        return z, z_dot / z


def check_strips():
    potts = tuple(tuple(21 if a == b else 20 for b in range(3)) for a in range(3))
    cosine_twice = (2, 1, -1, -2, -1, 1)
    # Use powers of 101/100 and a constant scale to keep weights integral.
    clock_weights = {c: 101 ** (c + 2) * 100 ** (2 - c) for c in cosine_twice}
    clock = tuple(
        tuple(clock_weights[cosine_twice[(a - b) % 6]] for b in range(6))
        for a in range(6)
    )
    examples = (("3-state Potts", Strip(3, 2, potts)), ("6-state clock", Strip(6, 2, clock)))
    for name, strip in examples:
        q, h = strip.q, strip.rows
        tested = 0
        for length in (1, 2, 4, 8):
            bounds = [
                (1 - length, length), (-length, length),
                (1 - length, length + 1), (-length, length + 1),
            ]
            top = {x: (x * x + x + 1) % q for x in range(-length, length + 2)}
            bottom = {x: (2 * x + 2) % q for x in range(-length, length + 2)}
            for t in (F(0), F(1, 3), F(2, 3), F(1)):
                _, common = strip.response(*bounds[0], (0,) * h, (0,) * h, top, bottom, t)
                values = []
                for start, end in bounds:
                    left = tuple((start + 2 * y) % q for y in range(h))
                    right = tuple((end + y + 1) % q for y in range(h))
                    z, response = strip.response(start, end, left, right, top, bottom, t)
                    assert abs(response - common) <= F(4 * q * h, 4**length)
                    values.append(z)
                    tested += 1
                if t == 0:
                    z_b, z_ab, z_bc, z_abc = values
                    assert z_b * z_abc == z_ab * z_bc
        print(f"{name}: {tested} exact finite response and reference checks")


def check_recursion():
    l0 = 160
    size = l0
    for j in range(1, 5):
        width = 2 * (10 + j)
        s = ((j - 1) // 4 + 2) ** 2
        assert 3 * s * (width + 2) <= 2 * size
        print(f"packing level {j}: size {size}, width {width}, {s} overlaps")
        size = 4 * size // 3
    assert F(9, 4) * F(32, 24) < F(33, 25) ** 4
    assert F(4, 3) - F(1, l0) >= F(33, 25)
    first = 24 * l0 * F(4, 3) * F(1, 4**11)
    assert first * F(3, 2) < F(1, 10)
    retention = F(9, 10) ** 2 * F(1, 2) ** 8
    assert retention * F(3, 4) > F(3, 1280)
    print(f"first response error bound {first}; uniform gap via recursion > 3/1280")


if __name__ == "__main__":
    check_strips()
    check_recursion()
