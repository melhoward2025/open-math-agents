import PinnedSatelliteBars
import Mathlib.RingTheory.Algebraic.Integral

open Matrix Polynomial
open scoped MatrixGroups
namespace Satellite.KnotBar

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [CharZero L]

/-- A conic point on the first bar has two transcendental coordinates whenever
the squared first trace is transcendental. Completing the square makes this
independent of singularities of the conic. -/
theorem conic_transcendence {h c x y : L} (hh : h ≠ 0) (ah : IsAlgebraic k h)
    (ac : IsAlgebraic k c) (tx : Transcendental k (x^2))
    (eqn : x-2=h*(x^2+y^2+c^2-c*x*y-4)) : Transcendental k y := by
  intro ay
  let d := h*c*y+1
  let e := h*(y^2+c^2-4)+2
  have two : IsAlgebraic k (2:L) := isAlgebraic_natCast 2
  have four : IsAlgebraic k (4:L) := isAlgebraic_natCast 4
  have ad : IsAlgebraic k d := ((ah.mul ac).mul ay).add isAlgebraic_one
  have ae : IsAlgebraic k e := (ah.mul (((ay.pow 2).add (ac.pow 2)).sub four)).add two
  have sq : (2*h*x-d)^2 = d^2-4*h*e := by
    dsimp [d,e]
    linear_combination -4*h*eqn
  have root : IsAlgebraic k (2*h*x-d) :=
    IsAlgebraic.of_pow (by decide : 0 < 2) (sq ▸ (ad.pow 2).sub ((four.mul ah).mul ae))
  have h2 : 2*h ≠ 0 := mul_ne_zero (by norm_num) hh
  have solve : x = ((2*h*x-d)+d)/(2*h) := by field_simp; ring
  have ax : IsAlgebraic k x := by
    have ax₀ := (root.add ad).mul ((two.mul ah).inv)
    rw [← div_eq_mul_inv, ← solve] at ax₀
    exact ax₀
  exact tx (ax.pow 2)

omit [CharZero L] in
/-- Fixing any algebraic value of the free parameter makes both coordinates on
the second bar transcendental too. The condition includes U=1. -/
theorem second_transcendence {H c Q y X Y U : L}
    (aH : IsAlgebraic k H) (ac : IsAlgebraic k c) (aQ : IsAlgebraic k Q)
    (aU : IsAlgebraic k U) (hQ : Q≠0)
    (ty : Transcendental k y) (eqn : y-2=H*(X^2+Y^2+c^2-c*X*Y-4))
    (seam : X-Q*Y=U) :
    Transcendental k X ∧ Transcendental k Y := by
  have two : IsAlgebraic k (2:L) := isAlgebraic_natCast 2
  have four : IsAlgebraic k (4:L) := isAlgebraic_natCast 4
  have both (aX : IsAlgebraic k X) (aY : IsAlgebraic k Y) : False := by
    apply ty
    rw [show y = H*(X^2+Y^2+c^2-c*X*Y-4)+2 by linear_combination eqn]
    exact (aH.mul (((((aX.pow 2).add (aY.pow 2)).add (ac.pow 2)).sub
      ((ac.mul aX).mul aY)).sub four)).add two
  constructor
  · intro aX
    apply both aX
    have e : Y=(X-U)/Q := by field_simp; linear_combination -seam
    rw [e,div_eq_mul_inv]
    exact (aX.sub aU).mul aQ.inv
  · intro aY
    have e : X=U+Q*Y := by linear_combination seam
    exact both (e ▸ aU.add (aQ.mul aY)) aY

omit [CharZero L] in
/-- Equal transcendental traces on a matched edge supply an actual determinant-one
change of basis identifying the two boundary word matrices. -/
theorem conjugate_at_transcendental [IsAlgClosed L] {t : L} (ht : Transcendental k t)
    (A B : SL(2,L)) (hA : A.1.trace=t) (hB : B.1.trace=t) :
    ∃ G : SL(2,L), G*A*G⁻¹=B := by
  apply SatelliteConjugacy.conjugate_of_trace _ _ (hA.trans hB.symm)
  rw [hA]
  intro eqn
  exact ht (IsAlgebraic.of_pow (by decide : 0<2) (eqn ▸ isAlgebraic_natCast 4))

end Satellite.KnotBar

namespace Satellite.Crossing
open KnotBar

variable {k L : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field L]
  [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [IsAlgClosed L]

/-- All four polygon trace coordinates avoid every algebraic value, with fixed
representations on both satellites and a free handle representation. -/
def RegularPinnedBarPair (p p' : ℕ) (k L : Type*) [Field k] [Field L] [Algebra k L] : Prop :=
  ∃ (c : PinnedCharacter p k) (c' : PinnedCharacter p' k) (x y X Y Z : L),
    reading (satelliteU p) (satelliteLongitude p) (baseChange (L := L) c.rep) x y x ∧
    reading (satelliteU p') (satelliteLongitude p') (baseChange (L := L) c'.rep) X Y y ∧
    handleReading X x Y Z ∧ X-algebraMap k L c'.eigenMeridian*Y=1 ∧
    Function.Injective (aeval (x^2) : k[X] →ₐ[k] L) ∧
    Transcendental k x ∧ Transcendental k y ∧ Transcendental k X ∧ Transcendental k Y

private theorem diagram_reading {P : Type*} [Group P] {k L : Type*}
    [Field k] [Field L] [Algebra k L] (μ lng : P) (ρ : P →* SL(2,k))
    (q l : k) {x y t : L} (hq : q-q⁻¹ ≠ 0) (hl : l-l⁻¹ ≠ 0)
    (hm : (ρ μ).1 = MatchedTrace.diagSL q) (hp : (ρ lng).1 = MatchedTrace.diagSL l)
    (sh : ((l-l⁻¹)/(q-q⁻¹))^2=2)
    (eqn : t-2 = algebraMap k L 2*(x^2+y^2+(algebraMap k L (q+q⁻¹))^2-
      algebraMap k L (q+q⁻¹)*x*y-4)) :
    reading μ lng (baseChange (L := L) ρ) x y t := by
  let C := algebraMap k L
  have lift_diag (g : P) (z : k) (hg : (ρ g).1=MatchedTrace.diagSL z) :
      ((baseChange (L := L) ρ) g).1=MatchedTrace.diagSL (C z) := by
    change C.mapMatrix (ρ g).1 = _
    rw [hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [MatchedTrace.diagSL,C]
  have nz (z : k) (hz : z-z⁻¹ ≠ 0) : C z ≠ 0 := by
    apply (_root_.map_ne_zero C).mpr
    rintro rfl
    simp at hz
  have dq : C q-(C q)⁻¹≠0 := by simpa using (_root_.map_ne_zero C).mpr hq
  apply reading_of_peripheral μ lng _ (lift_diag μ q hm) (lift_diag lng l hp)
  apply MatchedTrace.peripheral_reading_of_conic (nz q hq) dq (nz l hl)
  rw [← sh] at eqn
  simpa only [C,map_pow,map_div₀,map_sub,map_inv₀,map_add] using eqn

/-- The literal trace-one pins admit a family with regular holonomy at every
matched polygon. This includes any repetitions of the two prime parameters. -/
theorem regular_prime_pinned_bars {p p' : ℕ}
    (prime : p.Prime) (large : 5≤p) (residue : p%3=2)
    (prime' : p'.Prime) (large' : 5≤p') (residue' : p'%3=2) :
    RegularPinnedBarPair p p' k L := by
  let C := algebraMap k L
  let : CharZero L := charZero_of_injective_algebraMap C.injective
  obtain ⟨c⟩ := has_pinned_character (k := k) prime large residue
  obtain ⟨d⟩ := has_pinned_character (k := k) prime' large' residue'
  let q := c.eigenMeridian
  let Q := d.eigenMeridian
  obtain ⟨x,y,X,Y,Z,he,hE,hZ,hU,detect⟩ := MatchedTrace.full_match_detects
    q 2 Q 2 c.meridian_gap (by norm_num) d.meridian_gap (by norm_num) (1:L) one_ne_zero
  have tx : Transcendental k (x^2) := transcendental_iff_injective.mpr detect
  have ty : Transcendental k y := conic_transcendence
    ((_root_.map_ne_zero C).mpr (by norm_num : (2:k)≠0)) (isAlgebraic_algebraMap 2)
    (isAlgebraic_algebraMap _) tx he
  have hQ : C Q≠0 := by
    apply (_root_.map_ne_zero C).mpr
    intro h0
    have hg : Q-Q⁻¹ ≠ 0 := d.meridian_gap
    simp [h0] at hg
  obtain ⟨tX,tY⟩ := second_transcendence (isAlgebraic_algebraMap (R:=k) 2)
    (isAlgebraic_algebraMap _) (isAlgebraic_algebraMap _) isAlgebraic_one hQ ty hE hU
  refine ⟨c,d,x,y,X,Y,Z,?_,?_,MatchedTrace.handle_bar_representation hZ,hU,detect,
    fun ax => tx (ax.pow 2),ty,tX,tY⟩
  · exact diagram_reading _ _ c.rep q c.eigenLongitude c.meridian_gap c.longitude_gap
      c.meridian c.longitude c.slope he
  · exact diagram_reading _ _ d.rep Q d.eigenLongitude d.meridian_gap d.longitude_gap
      d.meridian d.longitude d.slope hE

theorem regular_five_eleven_pinned_bars : RegularPinnedBarPair 5 11 k L :=
  regular_prime_pinned_bars (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end Satellite.Crossing
