"""Check degree 36 for the generic matched-quartic j-map in every characteristic >3.

Run with Python 3.8+ alongside quartic_certificate.py. The formulas are from
OpenAI, Exotic four-spheres detected by Khovanov homology, Prop. 3.2, pp. 24–26:
https://github.com/openai/math/blob/231fff3d84/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf

At both rational specializations q=2, Q=3. The second choice h=2, H'=1
supplements the paper's h=1, H'=2. Only 2 and 3 divide denominators or either
leading coefficient. Every field of characteristic p>3 therefore has at
least one specialization with deg(i)=12, deg(j4)=18, and nonzero resultant.
The script verifies this twice: by gcd of the two integer resultants, and
by polynomial gcds at every exceptional prime of the first specialization.
All operations in small characteristic are formal polynomial operations.

The nonvanishing leading coefficients and resultant give a nonempty open
parameter locus in each such characteristic. On that locus j4²/i³ and its
invertible Möbius transform, the Jacobian j-invariant, have degree 36.
Since p does not divide 36, this rational map of projective lines is separable.
The conclusion concerns the arithmetic of the matched quartic. The
additional conditions on knot characters and sewing in the paper are separate.
"""

from fractions import Fraction
from math import gcd

from quartic_certificate import (RESULTANT_FACTORS, interpolate, multiply, primitive,
                                product, quartic_invariants, remainder, resultant)


def combine(*terms):
    """Linear combination of polynomials in ascending coefficient order."""
    size = max(len(poly) for scalar, poly in terms)
    result = [0] * size
    for scalar, poly in terms:
        for k, value in enumerate(poly):
            result[k] += scalar * value
    return result


def conic_inverse(q):
    """Entries of the inverse of [[1,-q],[1,-1/q]], in row order."""
    divisor = q*q - 1
    return -1/divisor, q*q/divisor, -q/divisor, q/divisor


def conic_invariants(q, Q, h, H):
    """Build i=t^6 I and j4=t^9 J over Q directly from the conic equations."""
    q, Q, h, H = map(Fraction, (q, Q, h, H))
    c, C = q + 1/q, Q + 1/Q
    x0 = 2/(h*(4-c*c))
    y0 = c*x0/2
    b = (x0-2)/h - (x0*x0 + y0*y0 + c*c - c*x0*y0 - 4)
    a1, b1, g1, e1 = conic_inverse(q)
    tx, ty = [b1*b, x0, a1], [e1*b, y0, g1]
    # tB = (ty - 2t)/H + (4-C²)t, t²A = (tx)² - 4t².
    t = [0, 1]
    tB = combine((1/H, ty), (4-C*C-2/H, t))
    t2A = combine((1, multiply(tx, tx)), (-4, [0, 0, 1]))
    alpha, beta, gamma, epsilon = conic_inverse(Q)

    # Apply t-powers (2,0,3,1,4) to the five quartic coefficients.
    # This clears every Laurent denominator before computing I and J.
    a = combine((alpha**2, t2A))
    b0 = 4*gamma
    c3 = combine((2*alpha*beta, multiply(t2A, tB)), (-4, multiply(t, t2A)),
                 (-8, [0, 0, 0, 1]))
    d = combine((4*epsilon, tB))
    e = combine((beta**2, multiply(t2A, multiply(tB, tB))))
    t5 = [0]*5 + [1]
    i = combine((12, multiply(a, e)), (-3*b0, multiply(t5, d)), (1, multiply(c3, c3)))
    j4 = combine((72, multiply(a, multiply(c3, e))),
                 (9*b0, multiply(t5, multiply(c3, d))),
                 (-27, multiply(t5, multiply(a, multiply(d, d)))),
                 (-27*b0**2, multiply(t5, e)),
                 (-2, multiply(c3, multiply(c3, c3))))
    # Return descending coefficients, as required by the resultant routine.
    return i[::-1], j4[::-1]


def supported_at_2_and_3(n):
    if n == 0:
        return False
    n = abs(n)
    for p in (2, 3):
        while n % p == 0:
            n //= p
    return n == 1


def verify():
    first = conic_invariants(2, 3, 1, 2)
    second = conic_invariants(2, 3, 2, 1)
    vals_i, vals_j = zip(*(quartic_invariants(t) for t in range(1, 20)))
    if first != (interpolate(vals_i[:13]), interpolate(vals_j)):
        raise ValueError("Direct formulas disagree with the first exact interpolation")

    resultants = []
    for i, j4 in (first, second):
        if (len(i), len(j4)) != (13, 19):
            raise ValueError("Unexpected degrees")
        ci, f = primitive(i)
        cj, g = primitive(j4)
        for entry in (ci.numerator, ci.denominator, cj.numerator, cj.denominator, f[0], g[0]):
            if not supported_at_2_and_3(entry):
                raise ValueError("Unexpected content or leading coefficient")
        resultants.append(resultant(f, g))
    if resultants[0] != product(p**a for p, a in RESULTANT_FACTORS.items()):
        raise ValueError("First resultant disagrees with its certificate")
    common = gcd(*resultants)
    if common != 2**168 * 3**326:
        raise ValueError("Unexpected gcd of the two primitive resultants")

    # Direct polynomial cross-check of the second specialization, including p=13.
    for p in sorted(RESULTANT_FACTORS):
        if p <= 3:
            continue
        a, b = ([v.numerator*pow(v.denominator, -1, p) % p for v in poly] for poly in second)
        if not a[0] or not b[0]:
            raise ValueError(f"Degree dropped at p={p}")
        while b:
            a, b = b, remainder(a, b, p)
        if len(a) != 1:
            raise ValueError(f"Common root at p={p}")
        print(f"p={p}: degrees 12 and 18, final constant remainder {a[0]}")
    print("GCD of primitive resultants: 2^168 * 3^326")
    print("Verified: the generic matched-quartic j-map is separable of degree 36 in every characteristic >3.")


if __name__ == "__main__":
    verify()
