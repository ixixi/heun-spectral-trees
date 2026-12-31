"""Exact two-ray sign certificate for the low-order full-tie theorem.

Standard Python 3.10 or newer.  This checks only the finite lemma on
the two-ray boundary.  No numerical integration or floating point is used.
"""

from itertools import permutations
from math import factorial


def check(k):
    """Check all angular orders, radius orders and permitted exchanges."""
    n = k + 1
    if k not in (3, 4):
        raise ValueError("This certificate covers k = 3 and k = 4.")

    # Each pair (a,b) represents a+b*sqrt(2).
    def mul(x, y):
        a, b = x
        c, d = y
        return a*c + 2*b*d, a*d + b*c

    def sign(x):
        a, b = x
        if a*b >= 0:
            return (a+b > 0) - (a+b < 0)
        # The conjugate has the sign of a when a and b have opposite signs.
        value = a*(a*a - 2*b*b)
        return (value > 0) - (value < 0)

    # s[j] = sin(j*pi/k)/sin(pi/k), indexed modulo 2k.
    c = (1, 0) if k == 3 else (0, 1)
    s = [(0, 0), (1, 0)]
    for j in range(1, 2*k):
        a, b = mul(c, s[j])
        y, z = s[j-1]
        s.append((a-y, b-z))
    if s[k] != (0, 0) or s[2*k] != (0, 0) or s[k-1] != (1, 0):
        raise ArithmeticError("Invalid sine recurrence.")

    # A row is a tuple of k columns. Each column is a sum of terms
    # (j,t) representing s[j] * exp(i*t*pi/k).
    def radial(plus, minus):
        rows = [None]*n
        for start, phase0, order in [(0, 0, plus), (len(plus), 1, minus)]:
            for target in order:
                phase = phase0 - 2*(start+target)
                columns = [[] for _ in range(k)]
                for r, root in enumerate(order):
                    idx = r if start == 0 else n-r
                    if idx == 0 or idx == n:
                        for j in range(1, k+1):
                            columns[j-1].append((j-1 if idx == 0 else j, phase))
                    else:
                        columns[idx-1].append((1, phase))
                    if root == target:
                        break
                    phase += 1 if root < target else -1
                rows[start+target] = tuple(map(tuple, columns))
        return tuple(rows)

    def rotate(row, steps):
        return tuple(tuple((j, t+steps) for j, t in col) for col in row)

    def add(*rows):
        return tuple(sum(cols, ()) for cols in zip(*rows))

    def variants(rows):
        yield ("radial", -1), rows
        if k == 4:
            for i in range(n):
                j = (i+1) % n
                v, w = rows[i], rows[j]
                new = list(rows)
                new[i] = rotate(w, 2)
                new[j] = add(v, w, rotate(w, k+2))
                yield ("forward", i), tuple(new)
                new[i] = add(v, w, rotate(v, k-2))
                new[j] = rotate(v, -2)
                yield ("inverse", i), tuple(new)

    def entry(v, w, i, j):
        # Negative symmetrized imaginary product divided by sin(pi/k).
        a = b = 0
        for left, right in [(v[i], w[j]), (v[j], w[i])]:
            for h, t in left:
                for l, u in right:
                    y, z = mul(mul(s[h], s[l]), s[(t-u) % (2*k)])
                    a += y
                    b += z
        return sign((a, b))

    forms = positive = zero = 0
    for m in range(1, n):
        for plus in permutations(range(m)):
            for minus in permutations(range(n-m)):
                for operation, rows in variants(radial(plus, minus)):
                    for i in range(n):
                        v, w = rows[i], rows[(i+1) % n]
                        signs = [entry(v, w, r, t)
                                 for r in range(k) for t in range(k)]
                        if min(signs) < 0 or max(signs) != 1:
                            raise ArithmeticError((k, plus, minus, operation, i, signs))
                        forms += 1
                        positive += signs.count(1)
                        zero += signs.count(0)
    expected = n*sum(factorial(m)*factorial(n-m) for m in range(1, n))
    if k == 4:
        expected *= 1+2*n
    if forms != expected or positive+zero != k*k*forms:
        raise ArithmeticError("Incorrect enumeration count.")
    print(f"k={k}, forms={forms}, positive={positive}, zero={zero}, negative=0")


if __name__ == "__main__":
    check(3)
    check(4)
