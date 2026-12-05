"""Check the degree calculation in OpenAI, Exotic four-spheres detected by
Khovanov homology, Proposition 3.2, pp. 25–26 (December 4, 2026).

Run with Python 3.8 or newer. Only the standard library is required.
Source: https://github.com/openai/math/blob/231fff3d84/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf

The specialization (q,Q,h,H') = (2,3,1,2) has coefficients in Z_(101).
Write t for the first conic parameter. The Laurent exponents of x and B lie
in [-1,1], and those of A = x²-4 lie in [-2,2]. For the binary quartic
coefficients (a,b,c,d,e) below, the absolute exponents are bounded by
(2,0,3,1,4), respectively. The formulas for the invariants therefore give
polynomials i=t⁶I and j4=t⁹J of degrees at most 12 and 18.

The checks identify their printed reductions at 19 distinct nonzero points.
The degree bounds make these polynomial identities over F_101. We also
interpolate over Q, compute the integer resultant of the primitive
polynomial representatives by a fraction-free Sylvester determinant, and
verify its prime factorization. The maximum degrees and coprimality hold at
this specialization and consequently on a nonempty parameter open over Q.

In that open set J²/I³=j4²/i³ is a reduced rational map of degree 36.
The Jacobian j-invariant 1728·4I³/(4I³-J²) differs by a Möbius transformation
and has the same degree. This checks the arithmetic input for the paper's
non-uniruledness argument about the surface of matched characters.

For p>3, both contents are units at p. The leading coefficients of 4i³
in degree 36 and 4i³-j4² in degree 34 are units as well. Thus infinity
is always a pole of order two, and the only losses of degree come from
finite common roots. The output gives all reduced degrees for this
specialization. The paper imposes additional conditions on its generic
characters and good reductions in Proposition 3.3.
"""

from fractions import Fraction
from functools import reduce
from math import factorial, gcd, isqrt


PRIME = 101

# Coefficients in descending order, as printed on page 26.
I_COEFF = [85, 12, 91, 90, 95, 24, 23, 10, 48, 63, 72, 8, 22]
J_COEFF = [33, 26, 59, 82, 57, 1, 45, 98, 16, 62, 96, 56, 65, 97, 57, 61, 0, 42, 77]
REMAINDER_HEADS = [85, 57, 17, 70, 26, 75, 64, 5, 31, 58, 93, 49, 75]
RESULTANT_FACTORS = {
    2: 192, 3: 326, 13: 108, 4871: 3, 1489799: 3, 733519: 1,
    403584519994602697: 1, 206602561062617552681: 1,
    1128869292011303738551967: 1,
}

# For each large n, a Lucas witness and the prime factors of n-1 with multiplicity.
# The smaller factors can be checked by trial division.
LUCAS = {
    24057255602921: (6, [2, 2, 2, 5, 31, 97, 2447, 81737]),
    235807742812513: (5, [2, 2, 2, 2, 2, 3, 13, 13, 37, 392824349]),
    403584519994602697: (15, [2, 2, 2, 3, 3, 233, 24057255602921]),
    206602561062617552681: (3, [2, 2, 2, 5, 23, 3359, 119851, 557822731]),
    1128869292011303738551967: (5, [2, 211, 11344181, 235807742812513]),
}


def quartic_invariants(t):
    """Compute t⁶I and t⁹J over Q directly from the specialized conics."""
    t = Fraction(t)
    x = -t / 3 - Fraction(8, 9) - Fraction(169, 27) / t
    B = -t / 3 - Fraction(26, 3) - Fraction(169, 108) / t
    A = x*x - 4
    # Inverting the second conic's matrix M(3) gives
    # X = alpha*U + beta*B/U and Y = gamma*U + epsilon*B/U.
    alpha, beta, gamma, epsilon = [Fraction(n, 8) for n in (-1, 9, -3, 3)]
    a = alpha**2 * A
    b = 4 * gamma
    c = 2*alpha*beta*A*B - 4*A - 8
    d = 4*epsilon*B
    e = beta**2 * A * B**2
    I = 12*a*e - 3*b*d + c**2
    J = 72*a*c*e + 9*b*c*d - 27*a*d**2 - 27*e*b**2 - 2*c**3
    return t**6 * I, t**9 * J


def residue(r):
    return r.numerator * pow(r.denominator, -1, PRIME) % PRIME


def evaluate(coefficients, t):
    value = 0
    for c in coefficients:
        value = (value*t + c) % PRIME
    return value


def remainder(dividend, divisor, p=PRIME):
    """Polynomial long division in F_p[t], in descending coefficient order."""
    result = dividend[:]
    inverse = pow(divisor[0], -1, p)
    while len(result) >= len(divisor):
        factor = result[0] * inverse % p
        for k, coefficient in enumerate(divisor):
            result[k] = (result[k] - factor*coefficient) % p
        while result and result[0] == 0:
            result.pop(0)
    return result


def check_printed_residues():
    for t in range(1, 20):
        I, J = quartic_invariants(t)
        if (residue(I), residue(J)) != (evaluate(I_COEFF, t), evaluate(J_COEFF, t)):
            raise ValueError(f"Coefficient certificate failed at t={t}")
    if (len(I_COEFF), len(J_COEFF)) != (13, 19) or not J_COEFF[0]:
        raise ValueError("Unexpected degrees")
    previous, current = J_COEFF, I_COEFF
    for degree, head in zip(range(12, -1, -1), REMAINDER_HEADS):
        if len(current) != degree + 1 or current[0] != head:
            raise ValueError(f"Euclidean certificate failed at degree {degree}")
        previous, current = current, remainder(previous, current)
    if previous != [75] or current:
        raise ValueError("Expected a nonzero constant gcd")


def multiply(f, g):
    """Multiply dense polynomials whose coefficients are in descending order."""
    out = [0] * (len(f) + len(g) - 1)
    for j, a in enumerate(f):
        for k, b in enumerate(g):
            out[j + k] += a*b
    return out


def interpolate(values):
    """Reconstruct a polynomial from its exact values at 1, ..., len(values)."""
    differences = list(values)
    newton = []
    while differences:
        newton.append(differences[0] / factorial(len(newton)))
        differences = [b-a for a, b in zip(differences, differences[1:])]
    poly = [newton[-1]]
    for k in range(len(newton)-1, 0, -1):
        poly = multiply(poly, [1, -k])
        poly[-1] += newton[k-1]
    return poly


def primitive(poly):
    """Split a rational polynomial into its positive content and integer part."""
    denominator = 1
    for a in poly:
        denominator *= a.denominator // gcd(denominator, a.denominator)
    integers = [a.numerator * (denominator // a.denominator) for a in poly]
    common = reduce(gcd, integers)
    return Fraction(common, denominator), [a // common for a in integers]


def resultant(f, g):
    """Compute the integral Sylvester determinant by the Bareiss algorithm."""
    m, n = len(f)-1, len(g)-1
    matrix = [[0]*k + f + [0]*(n-1-k) for k in range(n)]
    matrix += [[0]*k + g + [0]*(m-1-k) for k in range(m)]
    last_pivot, sign = 1, 1
    for k in range(m+n-1):
        if matrix[k][k] == 0:
            row = next((i for i in range(k+1, m+n) if matrix[i][k]), None)
            if row is None:
                return 0
            matrix[k], matrix[row] = matrix[row], matrix[k]
            sign = -sign
        pivot = matrix[k][k]
        for i in range(k+1, m+n):
            for j in range(k+1, m+n):
                value = pivot*matrix[i][j] - matrix[i][k]*matrix[k][j]
                matrix[i][j], rem = divmod(value, last_pivot)
                if rem:
                    raise ArithmeticError("Bareiss division was not exact")
        last_pivot = pivot
    return sign*matrix[-1][-1]


def product(values):
    answer = 1
    for x in values:
        answer *= x
    return answer


def certified_prime(n):
    if n < 10**9:
        return n >= 2 and all(n % d != 0 for d in range(2, isqrt(n)+1))
    a, factors = LUCAS[n]
    if product(factors) != n-1 or pow(a, n-1, n) != 1:
        return False
    # Modulo every prime divisor of n, a has order divisible by n-1.
    return all(certified_prime(q) and gcd(pow(a, (n-1)//q, n)-1, n) == 1
               for q in set(factors))


def reduced_degree(f, g, p):
    """Degree of (J² : I³) after cancellation, with unit leading terms at p."""
    a = [c % p for c in multiply(multiply(f, f), f)]
    b = [c % p for c in multiply(g, g)]
    while b:
        a, b = b, remainder(a, b, p)
    return 36 - (len(a)-1)


def verify():
    check_printed_residues()
    vals_i, vals_j = zip(*(quartic_invariants(t) for t in range(1, 20)))
    i, j = interpolate(vals_i[:13]), interpolate(vals_j)
    content_i, f = primitive(i)
    content_j, g = primitive(j)
    if (content_i, content_j) != (Fraction(1, 2**12 * 3**14), Fraction(1, 2**17 * 3**21)):
        raise ValueError("Unexpected rational contents")
    if (f[0], g[0]) != (2**4 * 3**12, 2**6 * 3**18):
        raise ValueError("Unexpected leading coefficients")
    four_i_cubed = [4*a for a in multiply(multiply(i, i), i)]
    disc = [a - b for a, b in zip(four_i_cubed, multiply(j, j))]
    if disc[:3] != [0, 0, Fraction(1, 995328)] or 995328 != 2**12 * 3**5:
        raise ValueError("Unexpected leading term of 4i³-j4²")
    if not all(certified_prime(p) for p in RESULTANT_FACTORS):
        raise ValueError("Invalid primality certificate")
    expected = product(p**e for p, e in RESULTANT_FACTORS.items())
    if resultant(f, g) != expected:
        raise ValueError("Integer resultant does not match the claimed factorization")
    print("Verified the printed mod-101 calculation and the primitive integer resultant:")
    print(" * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in RESULTANT_FACTORS.items()))
    print("Verified degree 36 in characteristic zero and at every p>3 outside the list below.")
    print("The pole at infinity has order 2 at every p>3.")
    print("Exceptional prime: reduced degree")
    for p in sorted(RESULTANT_FACTORS):
        if p > 3:
            print(f"{p}: {reduced_degree(f, g, p)}")


if __name__ == "__main__":
    verify()
