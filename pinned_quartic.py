"""Check the fixed knot characters in characteristic zero by reduction at 97.

For each meridian eigenvalue q the knot data gives (q+q^-1)^2=2, hence q^4=-1.
All four eigenvalues lie in Q(zeta_8). Reducing zeta_8 to a primitive eighth
root modulo 97 is defined on every denominator in the conic formulas. The test
runs over all sixteen possible residue pairs, covering every original choice.
A nonzero resultant in the residue field proves a nonzero original resultant.
Run with Python 3.8+ alongside all_characteristics.py and quartic_certificate.py.
"""
from all_characteristics import conic_invariants
from quartic_certificate import remainder


def verify():
    prime = 97
    roots = [q for q in range(prime) if pow(q, 4, prime) == prime - 1]
    if roots != [33, 47, 50, 64]:
        raise ValueError("Expected four primitive eighth roots in the residue field")
    for q in roots:
        for Q in roots:
            def reduce_poly(poly):
                return [r.numerator * pow(r.denominator, -1, prime) % prime for r in poly]

            i, j4 = map(reduce_poly, conic_invariants(q, Q, 2, 2))
            if len(i) != 13 or len(j4) != 19 or not i[0] or not j4[0]:
                raise ValueError(f"Degree failure for {(q, Q)}")
            previous, current = j4, i
            while current:
                previous, current = current, remainder(previous, current, prime)
            if len(previous) != 1:
                raise ValueError(f"Common factor for {(q, Q)}")
    print("All 16 eigenvalue pairs give degree 36 for the fixed knot-character surface.")


if __name__ == "__main__":
    verify()
