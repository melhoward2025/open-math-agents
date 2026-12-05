# A uniform degree calculation for the matched knot characters

For the four-parameter family of binary quartics in Proposition 3.2 of OpenAI’s *Exotic four-spheres detected by Khovanov homology*, the generic Jacobian j-map has degree 36 in characteristic zero and in every prime characteristic greater than 3. This statement concerns the quartic family with parameters free. The paper imposes additional conditions when it chooses knot characters and constructs a closed four-manifold. [Manuscript, §3.3](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf)

## Two examples suffice

Use the paper’s notation for the quartic invariants and clear powers of the conic parameter T by setting i = T⁶I and j₄ = T⁹J₄. Their degrees are at most 12 and 18. For each of the following rational choices, clear denominators and divide each integer polynomial by its content. Write R for the resultant of the resulting two primitive polynomials.

| Choice | q | Q | h | H′ | Leading coefficient of primitive i | Leading coefficient of primitive j₄ |
|---|---:|---:|---:|---:|---:|---:|
| A | 2 | 3 | 1 | 2 | 8,503,056 | 24,794,911,296 |
| B | 2 | 3 | 2 | 1 | 8,503,056 | 24,794,911,296 |

The only primes in the contents and leading coefficients are 2 and 3. An exact integer calculation gives

$$
\gcd(|R_A|,|R_B|)=2^{168}3^{326}.
$$

Fix any prime ℓ greater than 3. At least one of the two resultants is nonzero modulo ℓ. In that example, both polynomials retain their full degrees and are coprime. Thus j₄²/i³ has degree 36. The Jacobian invariant is its fractional linear transform, given by 1728·4/(4−j₄²/i³), which preserves the degree in these characteristics. Nonvanishing of a leading coefficient or a resultant is an open condition. The example therefore proves degree 36 on a nonempty open subset of parameter space in each characteristic. The induced map is separable since ℓ does not divide 36.

The first example alone loses degree at exactly seven primes above 3. Its degree is 18 at 13, is 33 at 4871 and 1489799, and is 34 at 733519, 403584519994602697, 206602561062617552681 and 1128869292011303738551967. The second example has degree 36 at all seven.

## Connection to the four-torus problem

In the associated group calculations, the signed Dehn filling recovers the double-twist presentation with exponent −2p. At each prime p ≥ 5 congruent to 2 modulo 3 there are explicit representations with meridian trace squared equal to 2, crossing-circle trace 1 and preferred longitude trace 0. The peripheral parameter h is exactly 2. For p = 5 and 11 the two knot groups can be joined to the free pairs along their meridians. The resulting three group representations meet the paper’s trace equations with a squared polygon trace transcendental over the coefficient field. The calculation with these fixed knots and the degree calculation with free parameters establish different statements. [Double-twist presentation and preferred longitude, Tran, §§2.1–2.3](https://www.jstage.jst.go.jp/article/kodaimath/41/1/41_86/_article)

For these specific knot characters, q and Q are primitive eighth roots of unity. Both have squared trace 2 and both slope parameters equal 2. The fixed-character quartic also has Jacobian degree 36 in characteristic zero. In the conic coordinates, the first constant b is 9/8 and B = y/2 + 1 is nonconstant. Reducing in the eighth cyclotomic field at 97 sends q and Q into {33, 47, 50, 64}. All sixteen choices give coprime invariant polynomials of degrees 12 and 18. Their resultants and leading coefficients therefore survive in characteristic zero.

Applying the surface argument in Proposition 3.2 to this fixed example gives a geometric consequence. A nonconstant degree-36 j-map makes the quartic discriminant nonzero, so the generic fiber is a genus-one curve. Its relatively minimal Jacobian elliptic surface has χ(O) ≥ 36/12 = 3 and geometric genus at least 2. The degree-two divisor class on the quartic induces the generically finite separable map P ↦ [2P − D] to the Jacobian. Pullback gives a nonzero regular two-form on a smooth projective model of the matching surface. Consequently this fixed surface is not uniruled over characteristic zero. This deduction uses the surface theorems cited in the paper. [Manuscript, §3.3, pp. 25–26](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026/paper.pdf)

The exact arithmetic can be reproduced with standard Python. Run `python all_characteristics.py` for the two examples, `python quartic_certificate.py` for the seven exceptions to example A, and `python pinned_quartic.py` for the fixed knot characters. The Lean sources use Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The module `QuarticCoprime` also verifies integer Bézout identities for both primitive pairs and deduces that at least one pair is coprime over every field where 2 and 3 are nonzero.

The group calculations and the cohomology lemmas provide components of the formal verification. To deduce punctured-ball nonembedding by this route, the actual Khovanov sewing maps still have to realize the cap insertion and the required cohomological bounds. The ordinary mathematical deduction of the exotic four-torus uses the manuscript’s Theorem 1.1(3) directly. [Left to Solve problem](https://lefttosolve.com/p/mo-133797)
