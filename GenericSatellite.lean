import DoubleTwist
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import SatelliteCharacters
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Dominance of the crossing-circle trace on the explicit double-twist presentation. -/

open Matrix
open scoped MatrixGroups

namespace DoubleTwist
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem curve_parameter (L : K) : ∃ t : K, L*t*(t-2) = t-1 := by
  by_cases zero : L=0
  · exact ⟨1, by simp [zero]⟩
  obtain ⟨D,hD⟩ := IsAlgClosed.exists_pow_nat_eq ((1+2*L)^2-4*L) (by decide : 0 < 2)
  let t := (1+2*L+D)/(2*L)
  have h : 2*L*t = 1+2*L+D := by dsimp [t]; field_simp
  have eq : 4*L*(L*t*(t-2)-(t-1)) = 0 := by
    calc
      _ = (2*L*t-(1+2*L))^2-((1+2*L)^2-4*L) := by ring
      _ = 0 := by rw [h,add_sub_cancel_left,hD,sub_self]
  exact ⟨t, sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) zero))⟩

/-- All but the trace 2 and the zeros of the Chebyshev coefficient admit a point
of the cleared character curve with nonvanishing additive commutator determinant. -/
theorem curve_parameters_of_trace (s : K) (n : ℤ) (hs2 : s ≠ 2)
    (hp : (signed s n).1 ≠ 0) :
    ∃ c t L : K, s = sTrace c t ∧
      (signed s n).1 * L * (s-2) = (signed s n).1 + (signed s n).2 ∧
      L*t*(t-2)=t-1 ∧ (t-2)*(t+2-c^2) ≠ 0 := by
  let C := signed s n
  let L := (C.1+C.2)/(C.1*(s-2))
  have hs' : s-2 ≠ 0 := sub_ne_zero.mpr hs2
  have hL : C.1*L*(s-2) = C.1+C.2 := by
    have hc : C.1 ≠ 0 := hp
    dsimp only [L]
    field_simp
  obtain ⟨t,hq⟩ := curve_parameter L
  have ht : t ≠ 0 := by rintro rfl; norm_num at hq
  have ht2 : t-2 ≠ 0 := by
    intro bad
    have he := sub_eq_zero.mp bad
    rw [he] at hq
    norm_num at hq
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (t+2-(s-2)/(t^2*(t-2))) (by decide : 0<2)
  have hs : s = sTrace c t := by
    unfold sTrace
    rw [hc]
    field_simp
    ring
  refine ⟨c,t,L,hs,hL,hq,?_⟩
  intro bad
  apply hs2
  rw [hs,sTrace]
  have eq : t^2*(t-2)*(t+2-c^2) = 0 := by rw [mul_assoc,bad,mul_zero]
  rw [eq,add_zero]

/-- A generically prescribed trace actually occurs on the presented knot group. -/
theorem representation_with_trace (s : K) (n : ℤ) (hs2 : s ≠ 2)
    (hp : (signed s n).1 ≠ 0) :
    ∃ ρ : GroupOf n →* SL(2,K),
      let U := ρ (PresentedGroup.of .u)
      let V := ρ (PresentedGroup.of .v)
      trace (word U V).1 = s ∧ (U.1*V.1-V.1*U.1).det ≠ 0 := by
  obtain ⟨c,t,L,hs,hL,hq,hi⟩ := curve_parameters_of_trace s n hs2 hp
  obtain ⟨ρ,_,_,_,hw,hd⟩ := representation_of_curve hs hL hq hi
  exact ⟨ρ,hw,hd⟩

end DoubleTwist

#print axioms DoubleTwist.curve_parameters_of_trace
#print axioms DoubleTwist.representation_with_trace

/-! Polynomial specialization of the signed two-coefficient power recurrence. -/

namespace DoubleTwist

open Polynomial

/-- The recurrence for Wⁿ reduced in the basis W,1, before choosing a trace. -/
noncomputable def coefficientPolynomial : ℕ → ℚ[X] × ℚ[X]
  | 0 => (0, 1)
  | n+1 => let p := coefficientPolynomial n
           (X * p.1 + p.2, -p.1)

/-- Polynomial coefficients for all signed powers, including powers of W⁻¹. -/
noncomputable def signedPolynomial : ℤ → ℚ[X] × ℚ[X]
  | .ofNat n => coefficientPolynomial n
  | .negSucc n => let p := coefficientPolynomial (n+1)
                  (-p.1, X*p.1+p.2)

variable {K : Type*} [Field K]

theorem coefficients_at_two (n : ℕ) : coefficients (2 : K) n = ((n:K), 1 - (n:K)) := by
  induction n with
  | zero => simp [coefficients]
  | succ n ih =>
    apply Prod.ext <;> simp [coefficients, ih]
    ring

theorem signed_at_two (n : ℤ) : signed (2 : K) n = ((n:K), 1 - (n:K)) := by
  cases n with
  | ofNat n => simp [signed, coefficients_at_two]
  | negSucc n =>
    apply Prod.ext <;> simp [signed, coefficients_at_two, Int.cast_negSucc]
    ring

variable [CharZero K]

theorem coefficientPolynomial_eval (s : K) (n : ℕ) :
    (aeval s (coefficientPolynomial n).1, aeval s (coefficientPolynomial n).2) =
      coefficients s n := by
  induction n with
  | zero => simp [coefficientPolynomial, coefficients]
  | succ n ih =>
    simp [coefficientPolynomial, coefficients, ← ih]

theorem signedPolynomial_eval (s : K) (n : ℤ) :
    (aeval s (signedPolynomial n).1, aeval s (signedPolynomial n).2) = signed s n := by
  cases n with
  | ofNat n => exact coefficientPolynomial_eval s n
  | negSucc n =>
    simp only [signedPolynomial, signed, ← coefficientPolynomial_eval s (n+1), map_neg,
      map_add, map_mul, aeval_X]

/-- A polynomial which specializes nontrivially at 2 cannot vanish at a
transcendental trace. -/
private theorem survives_specialization {s : K} (hs : Transcendental ℚ s) {f : ℚ[X]}
    (hf : aeval (2 : ℚ) f ≠ 0) : aeval s f ≠ 0 := by
  intro h
  have eq := (transcendental_iff.mp hs) f h
  exact hf (by simp [eq])

/-- At a transcendental trace the W-coefficient is nonzero for every nonzero
signed exponent. Its specialization at trace two is the integer exponent. -/
theorem signed_fst_ne_zero_of_transcendental {s : K} (hs : Transcendental ℚ s)
    {n : ℤ} (hn : n ≠ 0) : (signed s n).1 ≠ 0 := by
  rw [← signedPolynomial_eval s n]
  apply survives_specialization hs
  have h := congrArg Prod.fst ((signedPolynomial_eval (2:ℚ) n).trans (signed_at_two n))
  change aeval (2:ℚ) (signedPolynomial n).1 = (n:ℚ) at h
  rw [h]
  exact_mod_cast hn

/-- The coefficient sum is nonzero even for exponent zero; at trace two
this sum specializes to one for every signed exponent. -/
theorem signed_sum_ne_zero_of_transcendental {s : K} (hs : Transcendental ℚ s)
    (n : ℤ) : (signed s n).1 + (signed s n).2 ≠ 0 := by
  rw [← signedPolynomial_eval s n]
  change aeval s (signedPolynomial n).1 + aeval s (signedPolynomial n).2 ≠ 0
  rw [← map_add]
  apply survives_specialization hs
  rw [map_add]
  have h := congrArg (fun z : ℚ × ℚ => z.1 + z.2)
    ((signedPolynomial_eval (2:ℚ) n).trans (signed_at_two n))
  change aeval (2:ℚ) (signedPolynomial n).1 + aeval (2:ℚ) (signedPolynomial n).2 =
    (n:ℚ) + (1-(n:ℚ)) at h
  rw [h, show (n:ℚ) + (1-(n:ℚ)) = 1 by ring]
  exact one_ne_zero

end DoubleTwist

#print axioms DoubleTwist.signed_at_two
#print axioms DoubleTwist.signed_fst_ne_zero_of_transcendental
#print axioms DoubleTwist.signed_sum_ne_zero_of_transcendental

/-! A transcendental trace avoids the branch and reducibility values of the companion
construction. The argument only requires a field containing the rationals. -/

namespace DoubleTwist

variable {K : Type*} [Field K] [Algebra ℚ K] {s z : K}

theorem transcendental_ne_two (hs : Transcendental ℚ s) : s ≠ 2 := by
  rintro rfl
  exact hs (isAlgebraic_natCast (R := ℚ) 2)

theorem transcendental_sq_ne_four (hs : Transcendental ℚ s) : s ^ 2 ≠ 4 := by
  intro h
  apply hs
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [h]
  exact isAlgebraic_natCast (R := ℚ) 4

/-- The squared trace avoids the companion's exceptional value for every root of unity. -/
theorem transcendental_sq_ne_companion (hs : Transcendental ℚ s) (m : ℕ)
    {N : ℕ} (hN : 0 < N) (hz : z ^ N = 1) : s ^ 2 ≠ -((z^m)⁻¹ - z^m)^2 := by
  have ha : IsAlgebraic ℚ z := IsAlgebraic.of_pow hN (hz ▸ isAlgebraic_one)
  have hm := ha.pow m
  have hi : IsAlgebraic ℚ (z^m)⁻¹ := IsAlgebraic.inv_iff.mpr hm
  intro he
  apply hs
  exact IsAlgebraic.of_pow (by decide : 0 < 2) (he ▸ ((hi.sub hm).pow 2).neg)

theorem transcendental_companion_regular (hs : Transcendental ℚ s) (m : ℕ)
    {N : ℕ} (hN : 0 < N) (hz : IsPrimitiveRoot z N) :
    s ≠ 2 ∧ s^2 ≠ 4 ∧ s^2 ≠ -((z^m)⁻¹ - z^m)^2 :=
  ⟨transcendental_ne_two hs, transcendental_sq_ne_four hs,
    transcendental_sq_ne_companion hs m hN hz.pow_eq_one⟩

end DoubleTwist

/-! A representation of the presented satellite group with a prescribed
transcendental boundary trace and a specified companion-axis character. -/
open Matrix
open scoped MatrixGroups

namespace Satellite.Crossing

theorem realizes_transcendental_trace {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {p m : ℕ} (hm : 0 < m) (hp : p = 2*m+1) (s z : K)
    (hs : Transcendental ℚ s) (hz : IsPrimitiveRoot z (2*p)) :
    ∃ Ψ : SatelliteGroup p →* SL(2,K),
      let U := Ψ (satelliteU p)
      let V := Ψ (satelliteV p)
      let W := twistWord U V
      W.1.trace = s ∧ (U.1*V.1-V.1*U.1).det ≠ 0 ∧
      Ψ (Splice.companion p j w (TorusKnot.meridian p)) = W ∧
      Ψ (Splice.companion p j w (TorusKnot.longitude p)) = -(W^(2*p))⁻¹ ∧
      (Ψ (Splice.companion p j w (TorusKnot.r p))).1.trace = z+z⁻¹ ∧
      Ψ (Splice.companion p j w (TorusKnot.fiber p)) = -1 := by
  obtain ⟨h2,h4,hgood⟩ := DoubleTwist.transcendental_companion_regular hs m (by omega) hz
  have hn : -((2*p : ℕ) : ℤ) ≠ 0 := by omega
  have hP := DoubleTwist.signed_fst_ne_zero_of_transcendental hs hn
  obtain ⟨c,t,L,he,hL,hq,hi⟩ := DoubleTwist.curve_parameters_of_trace s _ h2 hP
  obtain ⟨Ψ,_,_,_,hW,hirr,hmer,hlng,haxis,hfiber⟩ :=
    satellite_of_curve hm hp hz he hL hq hi h4 hgood
  exact ⟨Ψ,hW,hirr,hmer,hlng,haxis,hfiber⟩

noncomputable abbrev TraceField := AlgebraicClosure (RatFunc ℚ)
noncomputable def genericTrace : TraceField :=
  algebraMap (RatFunc ℚ) TraceField RatFunc.X

/-- In particular the family exists over the algebraic closure of the
rational function field, with the indeterminate itself as crossing-circle trace. -/
theorem rational_function_representation (p m : ℕ) (hm : 0 < m) (hp : p = 2*m+1) :
    ∃ Ψ : SatelliteGroup p →* SL(2,TraceField),
      (twistWord (Ψ (satelliteU p)) (Ψ (satelliteV p))).1.trace = genericTrace ∧
      Transcendental ℚ (twistWord (Ψ (satelliteU p)) (Ψ (satelliteV p))).1.trace := by
  have hx : Transcendental ℚ (RatFunc.X : RatFunc ℚ) := by
    have heq : (RatFunc.instAlgebraOfPolynomial ℚ ℚ) = (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) := Subsingleton.elim _ _
    have hx₀ := RatFunc.transcendental_X (K := ℚ)
    rw [heq] at hx₀
    exact hx₀
  have hs : Transcendental ℚ genericTrace :=
    (transcendental_algebraMap_iff (R := ℚ) (A := TraceField)
      (algebraMap (RatFunc ℚ) TraceField).injective).mpr hx
  have : NeZero ((2*p : ℕ) : TraceField) := ⟨by exact_mod_cast (show 2*p ≠ 0 by omega)⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot TraceField (2*p)
  obtain ⟨Ψ,hW,_⟩ := realizes_transcendental_trace hm hp genericTrace z hs hz
  exact ⟨Ψ,hW,hW ▸ hs⟩

end Satellite.Crossing

#print axioms Satellite.Crossing.realizes_transcendental_trace
#print axioms Satellite.Crossing.rational_function_representation
