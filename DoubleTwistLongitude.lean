import DoubleTwistTangent
import SatelliteCharacters
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The double-twist longitude along an actual branch

The group word from the oriented cap circuit gives a Fricke polynomial in the
two crossing traces for every signed twist. For the real branch at twist −10
the longitude trace has derivative 41 and the coefficient in (3.5) has derivative −13.
Every nearby parameter is realized by complex special linear matrices.

The canonical-longitude expression for the double-twist presentation agrees
with A. T. Tran, Kodai Mathematical Journal 41 (2018), §2.3.
-/

section
open Matrix
open scoped MatrixGroups
open Satellite.Crossing

namespace DoubleTwist

/-- The signed longitude trace for all twists and all paired meridians, written in
the two crossing traces using the signed Chebyshev coefficients. -/
theorem longitude_trace {K : Type*} [Field K] (U V : SL(2,K)) (n : ℤ) :
    let t := (U*V⁻¹).1.trace
    let W := twistWord U V
    let s := W.1.trace
    let A := (signed s n).1
    let B := (signed s n).2
    let hT := t^2-2
    let jT := A*s+2*B
    let cT := (A+B)*hT
    (outerWord U V (W^n)).1.trace = hT^2 + jT^2 + cT^2 - hT*jT*cT - 2 := by
  let t := (U*V⁻¹).1.trace
  let W := twistWord U V
  let s := W.1.trace
  let A := (signed s n).1
  let B := (signed s n).2
  let H := middleTwist U V
  let D := U⁻¹*V
  have tD : D.1.trace = t := by
    calc
      _ = (V⁻¹*U).1.trace := by rw [← Satellite.Traces.trace_inv D]; simp [D]
      _ = _ := trace_cyclic _ _
  have hH : H.1.trace = t^2-2 := by
    change (D^2).1.trace=_
    rw [trace_squared,trace_sub,trace_smul,trace_one,Fintype.card_fin,tD]
    simp [pow_two]
  have hWH : W*H=U*H*U⁻¹ := by
    change twistWord U V * H=_
    rw [← enclosed_product]
    change U*(H*U⁻¹*H⁻¹)*H=_
    group
  have trHW : (H.1*W.1).trace = H.1.trace := by
    change (H*W).1.trace=_
    rw [trace_cyclic,hWH,Satellite.Traces.trace_conj]
  have power : (W^n).1=A • W.1 + B • 1 := signed_power_matrix W n
  have hJ : (W^n).1.trace = A*s+2*B := by
    rw [power,trace_add,trace_smul,trace_smul,trace_one,Fintype.card_fin]
    change A*s+B*(2:ℕ)=_
    push_cast
    ring
  have hHJ : (H*W^n).1.trace = (A+B)*(t^2-2) := by
    rw [SpecialLinearGroup.coe_mul,power,mul_add,Matrix.mul_smul,Matrix.mul_smul,mul_one,
      trace_add,trace_smul,trace_smul,trHW,hH]
    change A*(t^2-2)+B*(t^2-2)=_
    ring
  change (H⁻¹*(W^n)⁻¹*H*W^n).1.trace = _
  rw [Satellite.Traces.fricke, hH, hJ, hHJ]

end DoubleTwist
end

section
open Filter Topology

namespace DoubleTwist.Tangent

noncomputable def middleTrace (s : ℝ) := t s ^ 2 - 2
noncomputable def twistTrace (s : ℝ) := A.eval s * s + 2 * B.eval s
noncomputable def mixedTrace (s : ℝ) := (A.eval s + B.eval s) * middleTrace s

/-- The Fricke polynomial of the matrix commutator giving the longitude. -/
noncomputable def longitudeTrace (s : ℝ) :=
  middleTrace s^2+twistTrace s^2+mixedTrace s^2-middleTrace s*twistTrace s*mixedTrace s-2

/-- The square of the longitude coefficient in the meridian basis, equation (3.5). -/
noncomputable def longitudeSlope (s : ℝ) := (longitudeTrace s^2-4)/(cSq s-4)

@[simp] theorem middle_one : middleTrace 1 = -1 := by norm_num [middleTrace]
@[simp] theorem twist_one : twistTrace 1 = -1 := by norm_num [twistTrace]
@[simp] theorem mixed_one : mixedTrace 1 = 0 := by norm_num [mixedTrace]
@[simp] theorem longitude_one : longitudeTrace 1 = 0 := by norm_num [longitudeTrace]
@[simp] theorem slope_one : longitudeSlope 1 = 2 := by norm_num [longitudeSlope]

theorem deriv_middle : HasDerivAt middleTrace (-14) 1 := by
  have d := deriv_t.pow 2
  norm_num at d
  exact d.sub_const 2

theorem deriv_twist : HasDerivAt twistTrace (-10) 1 := by
  have d := (deriv_A.mul (hasDerivAt_id (1:ℝ))).add (deriv_B.const_mul 2)
  norm_num at d
  exact d

theorem deriv_mixed : HasDerivAt mixedTrace 7 1 := by
  have d := (deriv_A.add deriv_B).mul deriv_middle
  norm_num [Pi.add_apply] at d
  exact d

theorem deriv_longitude : HasDerivAt longitudeTrace 41 1 := by
  have d := ((((deriv_middle.pow 2).add (deriv_twist.pow 2)).add (deriv_mixed.pow 2)).sub
    ((deriv_middle.mul deriv_twist).mul deriv_mixed))
  norm_num [Pi.mul_apply] at d
  exact d.sub_const 2

theorem deriv_slope : HasDerivAt longitudeSlope (-13) 1 := by
  have d := ((deriv_longitude.pow 2).sub_const 4).div (deriv_cSq.sub_const 4) (by norm_num)
  norm_num [Pi.pow_apply] at d
  exact d

theorem nearby_slope_nonzero : ∀ᶠ s : ℝ in 𝓝 1, longitudeSlope s ≠ 0 :=
  deriv_slope.continuousAt.eventually_ne (by norm_num)

end DoubleTwist.Tangent
end

section
open Matrix Filter Topology
open scoped MatrixGroups

namespace DoubleTwist.Tangent.LongitudeCurve

private lemma coefficients_ofReal (s : ℝ) (n : ℕ) :
    coefficients (s : ℂ) n = (((coefficients s n).1 : ℂ), ((coefficients s n).2 : ℂ)) := by
  induction n with
  | zero => simp [coefficients]
  | succ i h => simp [coefficients, h]

lemma signed_ofReal (s : ℝ) (n : ℤ) :
    signed (s : ℂ) n = (((signed s n).1 : ℂ), ((signed s n).2 : ℂ)) := by
  cases n <;> simp [signed, coefficients_ofReal]

/-- The nearby solutions give representations of the actual double-twist presentation.
The common-eigenline obstruction remains nonzero on the neighborhood. -/
theorem nearby_representations :
    ∀ᶠ s : ℝ in 𝓝 1, ∃ (c : ℂ) (ρ : GroupOf (-10) →* SL(2,ℂ)),
      let U := ρ (PresentedGroup.of .u)
      let V := ρ (PresentedGroup.of .v)
      c ^ 2 = (cSq s : ℂ) ∧ trace U.val = c ∧ trace V.val = c ∧
      trace (U*V⁻¹).val = (t s : ℂ) ∧ trace (word U V).val = (s : ℂ) ∧
      (U.val*V.val-V.val*U.val).det ≠ 0 := by
  have hdis := ((deriv_t.sub_const 2).mul ((deriv_t.add_const 2).sub deriv_cSq)).continuousAt.eventually_ne
    (by norm_num : (t 1-2)*(t 1+2-cSq 1) ≠ 0)
  filter_upwards [nearby_solutions, hdis] with s h he
  obtain ⟨hl,hq,hs⟩ := h
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (cSq s : ℂ) (by decide : 0 < 2)
  have hs' : (s : ℂ) = sTrace c (t s) := by
    rw [sTrace, hc]
    exact_mod_cast hs
  have hl' : (signed (s : ℂ) (-10)).1 * (L s : ℂ) * ((s:ℂ)-2) =
      (signed (s : ℂ) (-10)).1 + (signed (s : ℂ) (-10)).2 := by
    rw [signed_ofReal]
    dsimp only
    exact_mod_cast hl
  have hq' : (L s : ℂ) * (t s : ℂ) * ((t s : ℂ)-2) = (t s : ℂ)-1 := by exact_mod_cast hq
  have he' : ((t s : ℂ)-2)*((t s : ℂ)+2-c^2) ≠ 0 := by
    rw [hc]
    exact_mod_cast (show (t s-2)*(t s+2-cSq s) ≠ 0 from he)
  obtain ⟨ρ, hu,hv,ht,hw,hir⟩ := representation_of_curve hs' hl' hq' he'
  exact ⟨c,ρ,hc,hu,hv,ht,hw,hir⟩

/-- The squared meridian trace of these representations is not locally constant. -/
theorem squared_trace_varies : ¬ (∀ᶠ s : ℝ in 𝓝 1, cSq s = cSq 1) := by
  intro h
  have d : HasDerivAt cSq 0 1 := (hasDerivAt_const 1 (cSq 1)).congr_of_eventuallyEq h
  have contra := deriv_cSq.unique d
  norm_num at contra

end DoubleTwist.Tangent.LongitudeCurve
end

open Matrix Filter Topology
open scoped MatrixGroups
open Satellite.Crossing

namespace DoubleTwist.Tangent

theorem longitude_on_branch (s : ℝ) {U V : SL(2,ℂ)}
    (hT : (U*V⁻¹).val.trace = (t s : ℂ)) (hW : (twistWord U V).val.trace = (s : ℂ)) :
    (outerWord U V ((twistWord U V)^(-10 : ℤ))).val.trace = (longitudeTrace s : ℂ) := by
  have hcoef := LongitudeCurve.signed_ofReal s (-10)
  rw [coefficients_eq] at hcoef
  rw [longitude_trace]
  rw [hT, hW, hcoef]
  simp [longitudeTrace, middleTrace, twistTrace, mixedTrace]

theorem nearby_longitudes :
    ∀ᶠ s : ℝ in 𝓝 1, ∃ (c : ℂ) (ρ : GroupOf (-10) →* SL(2,ℂ)),
      let U := ρ (PresentedGroup.of .u)
      let V := ρ (PresentedGroup.of .v)
      let W := twistWord U V
      let Λ := outerWord U V (W ^ (-10 : ℤ))
      c^2 = (cSq s : ℂ) ∧ U.val.trace = c ∧ V.val.trace = c ∧
      W.val.trace = (s : ℂ) ∧ Λ.val.trace = (longitudeTrace s : ℂ) ∧
      (Λ.val.trace^2 - 4)/(c^2-4) = (longitudeSlope s : ℂ) ∧
      (Λ.val.trace^2 - 4)/(c^2-4) ≠ 0 ∧ (U.val*V.val-V.val*U.val).det ≠ 0 := by
  filter_upwards [LongitudeCurve.nearby_representations,nearby_slope_nonzero] with s h hne
  obtain ⟨c,ρ,hc,hU,hV,hT,hW,hir⟩ := h
  have hl := longitude_on_branch s hT hW
  refine ⟨c,ρ,hc,hU,hV,hW,hl,?_,?_,hir⟩
  · rw [hl,hc]
    simp [longitudeSlope]
  · rw [hl,hc]
    exact_mod_cast hne

end DoubleTwist.Tangent

#print axioms DoubleTwist.longitude_trace
#print axioms DoubleTwist.Tangent.deriv_longitude
#print axioms DoubleTwist.Tangent.deriv_slope
#print axioms DoubleTwist.Tangent.nearby_longitudes
