import DoubleTwist
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Polynomial Filter Topology

namespace DoubleTwist.Tangent

/-- The two signed power coefficients for twist exponent minus ten. -/
noncomputable def A : ℝ[X] := -X^9+8*X^7-21*X^5+20*X^3-5*X
noncomputable def B : ℝ[X] := X^10-9*X^8+28*X^6-35*X^4+15*X^2-1

lemma coefficients_eq (s : ℝ) : signed s (-10) = (A.eval s, B.eval s) := by
  rw [show (-10 : ℤ) = Int.negSucc 9 from rfl]
  ext <;> norm_num [signed, coefficients,A,B] <;> ring

@[simp] lemma A_one : A.eval 1 = 1 := by norm_num [A]
@[simp] lemma B_one : B.eval 1 = -1 := by norm_num [B]
lemma deriv_A : HasDerivAt A.eval (-3) 1 := by
  have hd : A.derivative.eval 1 = -3 := by norm_num [A, derivative_X_pow, derivative_mul]
  simpa only [hd] using A.hasDerivAt (1:ℝ)
lemma deriv_B : HasDerivAt B.eval (-4) 1 := by
  have hd : B.derivative.eval 1 = -4 := by norm_num [B, derivative_X_pow, derivative_mul]
  simpa only [hd] using B.hasDerivAt (1:ℝ)

noncomputable def L (s : ℝ) := (A.eval s + B.eval s)/(A.eval s * (s-2))
noncomputable def y (s : ℝ) := (1 + 2*L s + Real.sqrt (1+4*(L s)^2))/2
noncomputable def t (s : ℝ) := (y s)⁻¹
noncomputable def cSq (s : ℝ) := t s + 2 - (s-2)/((t s)^2*(t s-2))

@[simp] lemma L_one : L 1 = 0 := by norm_num [L]
@[simp] lemma y_one : y 1 = 1 := by norm_num [y]
@[simp] lemma t_one : t 1 = 1 := by norm_num [t]
@[simp] lemma cSq_one : cSq 1 = 2 := by norm_num [cSq]

theorem deriv_L : HasDerivAt L 7 1 := by
  have d := (deriv_A.add deriv_B).div (deriv_A.mul ((hasDerivAt_id (1:ℝ)).sub_const 2))
    (by norm_num)
  norm_num [Pi.mul_apply,Pi.add_apply] at d
  exact d

theorem deriv_y : HasDerivAt y 7 1 := by
  have h := (((deriv_L.pow 2).const_mul 4).const_add 1).sqrt (by norm_num)
  have d := (((deriv_L.const_mul 2).const_add 1).add h).div_const 2
  norm_num [Pi.pow_apply] at d
  exact d

theorem deriv_t : HasDerivAt t (-7) 1 := by
  have d := deriv_y.inv (by simp)
  norm_num at d
  exact d

theorem deriv_cSq : HasDerivAt cSq (-13) 1 := by
  have d := ((hasDerivAt_id (1:ℝ)).sub_const 2).div ((deriv_t.pow 2).mul (deriv_t.sub_const 2))
    (by norm_num)
  have dd := (deriv_t.add_const 2).sub d
  norm_num [Pi.mul_apply, Pi.pow_apply] at dd
  exact dd

/-- The unit partial derivative in the y coordinate at the selected root. -/
theorem vertical_deriv :
    HasDerivAt (fun v : ℝ => v^2 - (1+2*L 1)*v + L 1) 1 1 := by
  have d := ((hasDerivAt_id (1:ℝ)).pow 2).sub (hasDerivAt_id (1:ℝ))
  norm_num [Pi.pow_apply, Pi.sub_apply] at d ⊢
  exact d

/-- Choosing the positive square root solves the quadratic exactly, for every s. -/
lemma quad (s : ℝ) : y s ^ 2 - (1+2*L s)*y s + L s = 0 := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ 1+4*(L s)^2)
  dsimp only [y]
  linear_combination h / 4

/-- This is a genuine real branch through the given point. The two cleared signed
Chebyshev and conic equations and the squared-meridian trace equation all hold on
a neighborhood, so the nonzero first derivative belongs to actual nearby solutions. -/
theorem nearby_solutions :
    ∀ᶠ s in 𝓝 (1:ℝ),
      (signed s (-10)).1 * L s * (s-2) = (signed s (-10)).1 + (signed s (-10)).2 ∧
      L s * t s * (t s - 2) = t s - 1 ∧
      s = 2 + (t s)^2 * (t s - 2) * (t s + 2 - cSq s) := by
  have hn := (deriv_A.mul ((hasDerivAt_id (1:ℝ)).sub_const 2)).continuousAt.eventually_ne
    (by norm_num : A.eval 1 * ((1:ℝ)-2) ≠ 0)
  have hy := deriv_y.continuousAt.eventually_ne (by norm_num : y 1 ≠ 0)
  have ht := ((deriv_t.pow 2).mul (deriv_t.sub_const 2)).continuousAt.eventually_ne
    (by norm_num : t 1 ^ 2 * (t 1-2) ≠ 0)
  filter_upwards [hn,hy,ht] with s hs hys hts
  rw [coefficients_eq]
  change A.eval s * L s * (s-2) = A.eval s+B.eval s ∧ _
  refine ⟨?_, ?_, ?_⟩
  · change A.eval s * ((A.eval s+B.eval s)/(A.eval s*(s-2))) * (s-2) = _
    rw [mul_right_comm]
    exact mul_div_cancel₀ _ hs
  · have htpos := quad s
    change L s * (y s)⁻¹ * ((y s)⁻¹-2) = (y s)⁻¹-1
    field_simp
    linear_combination htpos
  · dsimp only [cSq]
    change (t s)^2*(t s-2) ≠ 0 at hts
    have hsc : t s^2*(t s-2)*((s-2)/(t s^2*(t s-2))) = s-2 := mul_div_cancel₀ (s-2) hts
    linear_combination -hsc

end DoubleTwist.Tangent

#print axioms DoubleTwist.Tangent.deriv_cSq
#print axioms DoubleTwist.Tangent.nearby_solutions
