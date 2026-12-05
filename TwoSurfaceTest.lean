import ExoticFourTorus
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The paired torus surface and the empty filling

This file accompanies ExoticFourTorus.lean. Its final theorem checks a second
route to the torus conclusion, conditional on explicit local and global
geometric comparison results. It contains the conic and matrix computations
for the three local pieces in OpenAI's Khovanov paper and the deduction that
two matching comparison identities force the closed-surface class to lie
outside the line spanned by the empty surface. The local representatives do
not establish that these classes survive the global gluing.

Main theorems:
* MatchedTrace.three_bar_detection
* ConicComparison.paired_torus_and_vacuum_independent
* FourTorusConstruction.FillingDetection.exotic_torus_of_two_trace_values

References: OpenAI, Exotic four-spheres detected by Khovanov homology,
Theorem 1.2 and Proposition 3.2 (December 4, 2026); R. Gompf, Group actions,
corks and exotic smoothings of R⁴, p. 4 (arXiv:1705.06644).
-/

namespace MatchedTrace

/-- The factored conic in the shifted coordinates satisfies the original trace equation. -/
theorem equation_of_factored_conic {K : Type*} [Field K] [CharZero K]
    {q c h x₀ y₀ b x y : K}
    (hc : c = q + q⁻¹) (hn : h * (q - q⁻¹) ≠ 0)
    (hx₀ : x₀ = 2 / (h * (4 - c ^ 2))) (hy₀ : y₀ = c * x₀ / 2)
    (hb : b = (x₀ - 2) / h - (x₀ ^ 2 + y₀ ^ 2 + c ^ 2 - c * x₀ * y₀ - 4))
    (hf : (x - x₀ - q * (y - y₀)) * (x - x₀ - q⁻¹ * (y - y₀)) = b) :
    x - 2 = h * (x ^ 2 + y ^ 2 + c ^ 2 - c * x * y - 4) := by
  have hh : h ≠ 0 := left_ne_zero_of_mul hn
  have hd : q - q⁻¹ ≠ 0 := right_ne_zero_of_mul hn
  have hq : q ≠ 0 := by
    intro z
    subst q
    simp at hd
  have hi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  have hhyp : 4 - c ^ 2 = -(q - q⁻¹) ^ 2 := by
    rw [hc]
    linear_combination -4 * hi
  have hcne : 4 - c ^ 2 ≠ 0 := hhyp ▸ neg_ne_zero.mpr (pow_ne_zero _ hd)
  have centerX : h * (4 - c ^ 2) * x₀ = 2 := by
    rw [hx₀]
    field_simp
  have centerY : 2 * y₀ = c * x₀ := by rw [hy₀]; ring
  have slope : h * (2 * x₀ - c * y₀) = 1 := by
    linear_combination centerX / 2 - (h * c / 2) * centerY
  have translated : (x - x₀) ^ 2 + (y - y₀) ^ 2 - c * (x - x₀) * (y - y₀) = b := by
    rw [← hf, hc]
    linear_combination -(y - y₀) ^ 2 * hi
  have constantTerm :
      h * (b + (x₀ ^ 2 + y₀ ^ 2 + c ^ 2 - c * x₀ * y₀ - 4)) = x₀ - 2 := by
    rw [hb]
    field_simp
    ring
  linear_combination -constantTerm - h * translated - (x - x₀) * slope - h * (y - y₀) * centerY

end MatchedTrace

namespace MatchedTrace

/-- The hyperbola parameter gives the second trace-bar equation over the base field. -/
theorem second_bar_match {K : Type*} [Field K] {Q C H U B X Y y : K}
    (hC : C = Q + Q⁻¹) (hH : H ≠ 0) (hU : U ≠ 0) (hQ : Q - Q⁻¹ ≠ 0)
    (hB : B = (y - 2) / H - C ^ 2 + 4)
    (hX : X = (Q * (B / U) - Q⁻¹ * U) / (Q - Q⁻¹))
    (hY : Y = (B / U - U) / (Q - Q⁻¹)) :
    y - 2 = H * (X ^ 2 + Y ^ 2 + C ^ 2 - C * X * Y - 4) := by
  have hq : Q ≠ 0 := by
    intro e
    subst Q
    simp at hQ
  have hi : Q * Q⁻¹ = 1 := mul_inv_cancel₀ hq
  have first : X - Q * Y = U := by
    rw [hX, hY, ← mul_div_assoc _ (B / U - U) _, ← sub_div, div_eq_iff hQ]
    ring
  have second : X - Q⁻¹ * Y = B / U := by
    rw [hX, hY, ← mul_div_assoc _ (B / U - U) _, ← sub_div, div_eq_iff hQ]
    ring
  have quad : X ^ 2 + Y ^ 2 - C * X * Y = B :=
    calc
      _ = (X - Q * Y) * (X - Q⁻¹ * Y) := by
        rw [hC]
        linear_combination -Y ^ 2 * hi
      _ = B := by rw [first, second]; field_simp
  have scaled : H * (B + C ^ 2 - 4) = y - 2 := by
    rw [hB]
    field_simp
    ring
  linear_combination -scaled - H * quad

/-- Over any algebraically closed extension the final Fricke discriminant has a square root. -/
theorem fricke_cover {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (X x Y : K) : ∃ Z : L,
      Z ^ 2 = ((algebraMap K L X) ^ 2 - 4) * ((algebraMap K L x) ^ 2 - 4) +
        4 * (algebraMap K L Y - 2) :=
  IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2)

end MatchedTrace

/-! The first conic on the matched-character chart, from Proposition 3.2
of *Exotic four-spheres detected by Khovanov homology*. -/

open Polynomial
noncomputable section
namespace MatchedTrace

variable {k : Type*} [Field k]

/-- The first two coordinates of the explicit chart in Proposition 3.2.
The function field parameter is T, and the conic's other coordinate is b/T. -/
def x (q b x₀ : k) : RatFunc k :=
  RatFunc.C x₀ +
    (RatFunc.C q * (RatFunc.C b / RatFunc.X) - RatFunc.C q⁻¹ * RatFunc.X) /
      RatFunc.C (q - q⁻¹)

def y (q b y₀ : k) : RatFunc k :=
  RatFunc.C y₀ + (RatFunc.C b / RatFunc.X - RatFunc.X) / RatFunc.C (q - q⁻¹)

/-- The two rows of M(q) undo the parametrization, including the coefficient b. -/
theorem chart_rows (q b x₀ y₀ : k) (hd : q - q⁻¹ ≠ 0) :
    (x q b x₀ - RatFunc.C x₀) - RatFunc.C q * (y q b y₀ - RatFunc.C y₀) = RatFunc.X ∧
    (x q b x₀ - RatFunc.C x₀) - RatFunc.C q⁻¹ * (y q b y₀ - RatFunc.C y₀) =
      RatFunc.C b / RatFunc.X := by
  have hd' : RatFunc.C (q - q⁻¹) ≠ 0 := (_root_.map_ne_zero _).mpr hd
  simp only [map_sub] at hd'
  have rows (Q Q' t v : RatFunc k) (hn : Q-Q' ≠ 0) :
      (Q*v-Q'*t)/(Q-Q')-Q*((v-t)/(Q-Q'))=t ∧
      (Q*v-Q'*t)/(Q-Q')-Q'*((v-t)/(Q-Q'))=v := by
    constructor <;> field_simp <;> ring
  simpa only [x, y, map_sub, add_sub_cancel_left] using
    rows (RatFunc.C q) (RatFunc.C q⁻¹) RatFunc.X (RatFunc.C b/RatFunc.X) hd'


/-- If x were constant, the free parameter T would satisfy a degree-two polynomial
whose leading coefficient is the nonzero number q⁻¹. -/
theorem x_transcendental (q b x₀ : k) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) :
    Transcendental k (x q b x₀) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨a, ha⟩
  let f : k[X] := C q⁻¹ * X ^ 2 + C ((a - x₀) * (q - q⁻¹)) * X - C (q*b)
  have fne : f ≠ 0 := by
    intro h
    have hh := congrArg (fun p : k[X] ↦ p.coeff 2) h
    change f.coeff 2 = (0 : k[X]).coeff 2 at hh
    simp only [f, coeff_zero, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow,
      coeff_X, coeff_C] at hh
    exact (inv_ne_zero hq) (by simpa using hh)
  have hT : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hD : RatFunc.C (q-q⁻¹) ≠ 0 := (_root_.map_ne_zero _).mpr hd
  have h' : (RatFunc.C a - RatFunc.C x₀) * RatFunc.C (q-q⁻¹) =
        RatFunc.C q * (RatFunc.C b / RatFunc.X) - RatFunc.C q⁻¹ * RatFunc.X := by
    unfold x at ha
    calc
      _ = ((RatFunc.C q * (RatFunc.C b / RatFunc.X) - RatFunc.C q⁻¹ * RatFunc.X) /
          RatFunc.C (q - q⁻¹)) * RatFunc.C (q - q⁻¹) := by rw [← ha]; ring
      _ = _ := div_mul_cancel₀ _ hD
  apply RatFunc.transcendental_X (K := k)
  refine ⟨f, fne, ?_⟩
  simp only [f, map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, RatFunc.algebraMap_eq_C]
  have h'' := congrArg (fun z : RatFunc k ↦ z * RatFunc.X) h'
  change _ * RatFunc.X = _ * RatFunc.X at h''
  rw [sub_mul (RatFunc.C q * (RatFunc.C b / RatFunc.X)), mul_assoc (RatFunc.C q), div_mul_cancel₀ _ hT, map_sub] at h''
  linear_combination h''

/-- Polygon zero carries the ordinary squared trace x². Its evaluation admits no
nonzero scalar polynomial relation, in particular no relation between 1 and x². -/
theorem polygon_zero_detects (q b x₀ : k) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0) :
    Function.Injective (aeval (x q b x₀ ^ 2) : k[X] →ₐ[k] RatFunc k) :=
  transcendental_iff_injective.mp ((x_transcendental q b x₀ hq hd).pow (by decide : 0 < 2))

end MatchedTrace

open Polynomial
noncomputable section
namespace MatchedTrace

/-- For fixed first-bar constants, both the conic relation and transcendence hold at the
same point of the function field. -/
theorem first_bar_generic {k : Type*} [Field k] [CharZero k] (q h : k)
    (hh : h ≠ 0) (hd : q - q⁻¹ ≠ 0) :
    ∃ x y : RatFunc k,
      x - 2 = RatFunc.C h * (x^2+y^2+(RatFunc.C (q+q⁻¹))^2-RatFunc.C (q+q⁻¹)*x*y-4) ∧
      Transcendental k (x^2) := by
  let c := q+q⁻¹
  let x₀ := 2/(h*(4-c^2))
  let y₀ := c*x₀/2
  let b := (x₀-2)/h-(x₀^2+y₀^2+c^2-c*x₀*y₀-4)
  let C : k →+* RatFunc k := RatFunc.C
  have hq : q ≠ 0 := by rintro rfl; simp at hd
  refine ⟨x q b x₀, y q b y₀, ?_, (x_transcendental q b x₀ hq hd).pow (by decide : 0<2)⟩
  apply equation_of_factored_conic (q := C q) (x₀ := C x₀) (y₀ := C y₀) (b := C b)
  · simp [C]
  · simpa [C, map_sub] using
      (_root_.map_ne_zero C).mpr (mul_ne_zero hh hd)
  · simp [C, x₀, c, map_ofNat]
  · simp [C, y₀, c, map_ofNat]
  · simp [C, b, c, map_ofNat]
  · obtain ⟨f, g⟩ := chart_rows q b x₀ y₀ hd
    change (_ - RatFunc.C q * _) * (_ - (RatFunc.C q)⁻¹ * _) = RatFunc.C b
    rw [← map_inv₀, f, g, mul_comm, div_mul_cancel₀ _ RatFunc.X_ne_zero]

/-- The three scalar matching equations admit a common function-field point. The
zero-polygon squared trace at that point remains transcendental. The freely specified
second parameter U can itself be transcendental in the extension. -/
theorem full_match_detects {k L : Type*} [Field k] [CharZero k] [Field L]
    [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [IsAlgClosed L]
    (q h Q H : k) (hq : q-q⁻¹ ≠ 0) (hh : h ≠ 0)
    (hQ : Q-Q⁻¹ ≠ 0) (hH : H ≠ 0) (U : L) (hU : U ≠ 0) :
    let C := algebraMap k L
    ∃ x y X Y Z : L,
      x-2 = C h*(x^2+y^2+(C (q+q⁻¹))^2-C (q+q⁻¹)*x*y-4) ∧
      y-2 = C H*(X^2+Y^2+(C (Q+Q⁻¹))^2-C (Q+Q⁻¹)*X*Y-4) ∧
      Z^2 = (X^2-4)*(x^2-4)+4*(Y-2) ∧ X-C Q*Y = U ∧
      Function.Injective (aeval (x^2) : k[X] →ₐ[k] L) := by
  let C := algebraMap k L
  let f := algebraMap (RatFunc k) L
  obtain ⟨x, y, hfirst, htrans⟩ := first_bar_generic q h hh hq
  let x' := f x
  let y' := f y
  let d := C (Q+Q⁻¹)
  let B := (y'-2)/(C H)-d^2+4
  let X := (C Q*(B/U)-(C Q)⁻¹*U)/(C Q-(C Q)⁻¹)
  let Y := (B/U-U)/(C Q-(C Q)⁻¹)
  obtain ⟨Z, hZ⟩ := IsAlgClosed.exists_pow_nat_eq ((X^2-4)*(x'^2-4)+4*(Y-2)) (by decide : 0<2)
  refine ⟨x', y', X, Y, Z, ?_, ?_, hZ, ?_, ?_⟩
  · have hf := congrArg f hfirst
    simpa only [x', y', f, C, map_sub, map_add, map_mul, map_pow, map_ofNat,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply] using hf
  · apply second_bar_match (Q := C Q) (U := U) (B := B)
    · simp [C]
    · exact (_root_.map_ne_zero C).mpr hH
    · exact hU
    · simpa [map_sub] using (_root_.map_ne_zero C).mpr hQ
    · rfl
    · rfl
    · rfl
  · have hn : C Q - (C Q)⁻¹ ≠ 0 := by
      simpa [map_sub] using (_root_.map_ne_zero C).mpr hQ
    change X - C Q * Y = U
    dsimp only [X, Y]
    rw [← mul_div_assoc (C Q) (B/U-U) _, ← sub_div, div_eq_iff hn]
    ring
  · apply transcendental_iff_injective.mp
    simpa only [x', f, map_pow] using
      (transcendental_algebraMap_iff (R := k) (A := L) f.injective).mpr htrans

end MatchedTrace

open Matrix
noncomputable section
namespace MatchedTrace

variable {k : Type*} [Field k]
abbrev M₂ (k : Type*) := Matrix (Fin 2) (Fin 2) k

def diagSL (q : k) : M₂ k := !![q, 0; 0, q⁻¹]

lemma diagSL_inv (l : k) (hl : l ≠ 0) : (diagSL l)⁻¹ = diagSL l⁻¹ := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagSL, Matrix.mul_apply, Fin.sum_univ_two, hl]

/-- Free generators on a knot bar, with their product the prescribed meridian and with
the longitude held fixed. The output includes the commutator trace used in (3.6). -/
theorem peripheral_pair (q l x y : k) (hq : q ≠ 0) (hq' : q - q⁻¹ ≠ 0) (hl : l ≠ 0) :
    ∃ A B : M₂ k, A.det = 1 ∧ B.det = 1 ∧ A*B = diagSL q ∧ A.trace = x ∧ B.trace = y ∧
      (A * diagSL l * A⁻¹ * (diagSL l)⁻¹).trace =
        2 + ((l-l⁻¹)/(q-q⁻¹))^2 * (x^2+y^2+(q+q⁻¹)^2-(q+q⁻¹)*x*y-4) := by
  let d := (q*x-y)/(q-q⁻¹)
  let e := x-d
  let m := d*e-1
  let A : M₂ k := !![d, 1; m, e]
  let B : M₂ k := !![e*q, -q⁻¹; -m*q, d*q⁻¹]
  let A' : M₂ k := !![e, -1; -m, d]
  have iA : A⁻¹ = A' := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, A', m, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have detA : A.det = 1 := by simp only [A, m, Matrix.det_fin_two_of]; ring
  have de : d+e=x := by dsimp [e]; ring
  have he : e*q+d*q⁻¹=y := by
    calc
      _ = q*x - d*(q-q⁻¹) := by dsimp only [e]; ring
      _ = y := by rw [show d*(q-q⁻¹)=q*x-y from div_mul_cancel₀ _ hq']; ring
  have tr : x^2+y^2+(q+q⁻¹)^2-(q+q⁻¹)*x*y-4 = -(q-q⁻¹)^2*m := by
    rw [← de, ← he]
    dsimp only [m]
    field_simp
    ring
  have comm : (A * diagSL l * A⁻¹ * (diagSL l)⁻¹).trace = 2-(l-l⁻¹)^2*m := by
    rw [iA, diagSL_inv _ hl]
    simp [A, A', diagSL, Matrix.trace_fin_two, m]
    field_simp
    ring
  refine ⟨A, B, detA, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [B, Matrix.det_fin_two_of, m]
    field_simp
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, diagSL, Matrix.mul_apply, Fin.sum_univ_two, m] <;> ring
  · simpa [A, Matrix.trace_fin_two_of] using de
  · simpa [B, Matrix.trace_fin_two_of] using he
  · rw [comm, tr]
    have cancel (a s z : k) (hn : s ≠ 0) : 2 - a^2*z=2+(a/s)^2*(-s^2*z) := by
      field_simp
      ring
    exact cancel _ _ _ hq'

end MatchedTrace

open Matrix
open scoped MatrixGroups

namespace MatchedTrace

/-- Realize the prescribed handle-bar traces by an actual pair of special linear matrices.
The extra equality specifies the sheet of the Fricke discriminant cover. -/
theorem handle_bar_matrices {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {X x Y Z : K} (hZ : Z ^ 2 = (X ^ 2 - 4) * (x ^ 2 - 4) + 4 * (Y - 2)) :
    ∃ A B : SL(2,K),
      trace A.1 = X ∧ trace B.1 = x ∧ trace (A * B).1 = (X * x + Z) / 2 ∧
      trace (A * B * A⁻¹ * B⁻¹).1 = Y := by
  obtain ⟨D, hD⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 2 - 4) (by decide : 0 < 2)
  let u := (x + D) / 2
  let v := (x - D) / 2
  let t := (X * x + Z) / 2
  have hsum : u + v = x := by dsimp [u, v]; ring
  have hprod : u * v = 1 := by dsimp [u, v]; linear_combination -hD / 4
  let A : SL(2,K) := ⟨!![X, -1; 1, 0], by simp [det_fin_two_of]⟩
  let B : SL(2,K) := ⟨!![u, t-X*u; 0, v], by simpa [det_fin_two_of] using hprod⟩
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · simpa only [A, trace_fin_two_of] using (add_zero X)
  · simpa only [B, trace_fin_two_of] using hsum
  · change trace (!![X, -1; 1, 0] * !![u, t - X*u; 0, v]) = t
    rw [mul_fin_two, trace_fin_two_of]
    ring
  · change trace ((!![X, -1; 1, 0] * !![u, t-X*u; 0, v]) *
        adjugate !![X, -1; 1, 0] * adjugate !![u, t-X*u; 0, v]) = Y
    rw [adjugate_fin_two_of, adjugate_fin_two_of, mul_fin_two, mul_fin_two, mul_fin_two,
      trace_fin_two_of]
    calc
      _ = X ^ 2 + (u + v) ^ 2 + t ^ 2 - X * (u + v) * t - 2 := by
        linear_combination (X ^ 2 - 2) * hprod
      _ = Y := by rw [hsum]; dsimp [t]; linear_combination hZ / 4

/-- The generator matrices give a representation of the free fundamental group of the handle. -/
theorem handle_bar_representation {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {X x Y Z : K} (hZ : Z ^ 2 = (X ^ 2 - 4) * (x ^ 2 - 4) + 4 * (Y - 2)) :
    ∃ ρ : FreeGroup (Fin 2) →* SL(2,K),
      let a := FreeGroup.of (0 : Fin 2)
      let b := FreeGroup.of (1 : Fin 2)
      trace (ρ a).1 = X ∧ trace (ρ b).1 = x ∧
      trace (ρ (a * b)).1 = (X * x + Z) / 2 ∧ trace (ρ (a * b * a⁻¹ * b⁻¹)).1 = Y := by
  obtain ⟨A, B, hA, hB, hAB, hcomm⟩ := handle_bar_matrices hZ
  refine ⟨FreeGroup.lift ![A, B], ?_⟩
  simpa using And.intro hA (And.intro hB (And.intro hAB hcomm))

end MatchedTrace

open Matrix Polynomial
open scoped MatrixGroups

namespace MatchedTrace

/-- Two free matrices, their fixed peripheral meridian and longitude, and the three
ordinary readings that enter a knot bar. -/
def peripheral_reading {k : Type*} [Field k] (q l x y t : k) : Prop :=
  ∃ A B : M₂ k, A.det = 1 ∧ B.det = 1 ∧ A*B = diagSL q ∧ A.trace = x ∧ B.trace = y ∧
    (A * diagSL l * A⁻¹ * (diagSL l)⁻¹).trace = t

lemma peripheral_reading_of_conic {k : Type*} [Field k] {q l x y t : k}
    (hq : q ≠ 0) (hQ : q-q⁻¹ ≠ 0) (hl : l ≠ 0)
    (heq : t-2 = ((l-l⁻¹)/(q-q⁻¹))^2 * (x^2+y^2+(q+q⁻¹)^2-(q+q⁻¹)*x*y-4)) :
    peripheral_reading q l x y t := by
  obtain ⟨A,B,hA,hB,hm,ha,hb,hcomm⟩ := peripheral_pair q l x y hq hQ hl
  exact ⟨A,B,hA,hB,hm,ha,hb,hcomm.trans (by rw [← heq]; ring)⟩

/-- Matrix realization of the trace equations for the two free pairs with fixed
peripheral matrices and the free handle bar, retaining polygon-zero detection. -/
theorem three_bar_detection {k L : Type*} [Field k] [CharZero k] [Field L]
    [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [IsAlgClosed L]
    (q l Q L₀ : k) (hq : q-q⁻¹ ≠ 0) (hl : l-l⁻¹ ≠ 0)
    (hQ : Q-Q⁻¹ ≠ 0) (hL : L₀-L₀⁻¹ ≠ 0) (U : L) (hU : U ≠ 0) :
    let C := algebraMap k L
    ∃ x y X Y Z : L,
      peripheral_reading (C q) (C l) x y x ∧ peripheral_reading (C Q) (C L₀) X Y y ∧
      (∃ ρ : FreeGroup (Fin 2) →* SL(2,L),
        let a := FreeGroup.of (0 : Fin 2)
        let b := FreeGroup.of (1 : Fin 2)
        trace (ρ a).1 = X ∧ trace (ρ b).1 = x ∧
        trace (ρ (a * b)).1 = (X*x+Z)/2 ∧ trace (ρ (a*b*a⁻¹*b⁻¹)).1 = Y) ∧
      X-C Q*Y = U ∧ Function.Injective (aeval (x^2) : k[X] →ₐ[k] L) := by
  let C := algebraMap k L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let h := ((l-l⁻¹)/(q-q⁻¹))^2
  let H := ((L₀-L₀⁻¹)/(Q-Q⁻¹))^2
  have hh : h ≠ 0 := pow_ne_zero 2 (div_ne_zero hl hq)
  have hH : H ≠ 0 := pow_ne_zero 2 (div_ne_zero hL hQ)
  obtain ⟨x,y,X,Y,Z,he,hE,hZ,hU',ht⟩ := full_match_detects q h Q H hq hh hQ hH U hU
  have nz (z : k) (hz : z-z⁻¹ ≠ 0) : C z ≠ 0 := by
    apply (_root_.map_ne_zero C).mpr
    rintro rfl
    simp at hz
  have diff (z : k) (hz : z-z⁻¹ ≠ 0) : C z-(C z)⁻¹ ≠ 0 := by
    simpa [map_sub] using (_root_.map_ne_zero C).mpr hz
  refine ⟨x,y,X,Y,Z, peripheral_reading_of_conic (nz _ hq) (diff _ hq) (nz _ hl) ?_,
    peripheral_reading_of_conic (nz _ hQ) (diff _ hQ) (nz _ hL) ?_, handle_bar_representation hZ, hU', ht⟩
  · simpa [C, h, map_div₀] using he
  · simpa [C, H, map_div₀] using hE

end MatchedTrace

/-!
# Two detected fillings from a squared trace with nonzero differential

In the proof of Theorem 1.2 of *Exotic four-spheres detected by Khovanov
homology*, the closed evaluation and the ring of matched scalar functions map
to a common target. The ordinary squared polygon trace has nonzero differential,
and scalar functions inject after sewing. Two comparison identities then suffice
to separate the torus pair and the empty filling.

These lemmas concern coefficient rings and linear maps. The chart, the
nonzero differential at the chosen pin, and the sewing comparisons are inputs.
-/

namespace TracePair

universe u

variable {K A H W : Type u} [Field K] [CommRing A] [Algebra K A]
variable [AddCommGroup H] [Module K H] [AddCommGroup W] [Module K W]

/-- A regular function with nonzero Kähler differential cannot be a scalar. -/
theorem ne_scalar_of_differential {t : A} (ht : KaehlerDifferential.D K A t ≠ 0) (k : K) :
    k • (1 : A) ≠ t := by
  rintro rfl
  apply ht
  simp

/-- Index 0 is the paired torus class and index 1 is the vacuum.
No injectivity is required of the map out of the closed evaluation. -/
theorem detected_pair_of_nonscalar [Nontrivial A] (classes : Fin 2 → H) (closedMap : H →ₗ[K] W)
    (scalarMap : A →ₗ[K] W) (hinj : Function.Injective scalarMap) (t : A)
    (hnonscalar : ∀ a : K, a • (1 : A) ≠ t)
    (hvacuum : closedMap (classes 1) = scalarMap 1)
    (htorus : closedMap (classes 0) = scalarMap t) :
    LinearIndependent K classes := by
  apply linearIndependent_fin2.mpr
  constructor
  · intro h
    apply one_ne_zero (α := A)
    apply hinj
    simpa [h] using hvacuum.symm
  · intro k hk
    apply hnonscalar k
    apply hinj
    calc
      scalarMap (k • (1 : A)) = k • scalarMap 1 := scalarMap.map_smul k _
      _ = k • closedMap (classes 1) := by rw [hvacuum]
      _ = closedMap (k • classes 1) := (closedMap.map_smul k _).symm
      _ = scalarMap t := by rw [hk, htorus]

/-- The paper produces the nonscalar condition from a nonzero differential. -/
theorem detected_pair [Nontrivial A] (classes : Fin 2 → H) (closedMap : H →ₗ[K] W)
    (scalarMap : A →ₗ[K] W) (hinj : Function.Injective scalarMap) (t : A)
    (htrace : KaehlerDifferential.D K A t ≠ 0)
    (hvacuum : closedMap (classes 1) = scalarMap 1)
    (htorus : closedMap (classes 0) = scalarMap t) :
    LinearIndependent K classes :=
  detected_pair_of_nonscalar classes closedMap scalarMap hinj t
    (ne_scalar_of_differential htrace) hvacuum htorus

end TracePair

/-!
# From the polygon-zero conic to classes in a closed evaluation

The generic point of the full matching chart can have function field larger
than the rational function field of the first conic. Its coefficient map and
the sewing comparisons are supplied explicitly. No injectivity assumption
is needed on specialization of chart functions or on the map out of the
closed evaluation.
-/

namespace ConicComparison

open Polynomial Cardinal

universe u

variable {k A E H W : Type u} [Field k] [CommRing A] [Algebra k A]
variable [Field E] [Algebra k E]
variable [AddCommGroup H] [Module k H] [AddCommGroup W] [Module k W]

/-- The finite-stage matching and sewing inputs used here are precisely the
common images of the classes and powers, injectivity on the scalar side, and
realization of the squared polygon trace at the generic point of the chart. -/
theorem parallel_fillings_independent
    (q b x₀ : k) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (includeConic : RatFunc k →ₐ[k] E) (realize : A →ₐ[k] E)
    (trace : A) (hchart : realize trace = includeConic (MatchedTrace.x q b x₀ ^ 2))
    (closedMap : H →ₗ[k] W) (scalarMap : A →ₗ[k] W)
    (hscalar : Function.Injective scalarMap) (classes : ℕ → H)
    (hmatch : ∀ j, closedMap (classes j) = scalarMap (trace ^ j)) :
    LinearIndependent k classes := by
  let t := MatchedTrace.x q b x₀ ^ 2
  have hmon : LinearIndependent k (fun j : ℕ => (X : k[X]) ^ j) := by
    simpa only [Polynomial.coe_basisMonomials, ← Polynomial.X_pow_eq_monomial] using
      (Polynomial.basisMonomials k).linearIndependent
  have hconic : LinearIndependent k (fun j : ℕ => t ^ j) := by
    have h := hmon.map' (aeval t).toLinearMap
      (LinearMap.ker_eq_bot.mpr (MatchedTrace.polygon_zero_detects q b x₀ hq hd))
    simpa [Function.comp_def] using h
  have hext := hconic.map' includeConic.toLinearMap
    (LinearMap.ker_eq_bot.mpr includeConic.injective)
  have ha : LinearIndependent k (fun j : ℕ => trace ^ j) := by
    apply LinearIndependent.of_comp realize.toLinearMap
    simpa [Function.comp_def, hchart, t] using hext
  have hw := ha.map' scalarMap (LinearMap.ker_eq_bot.mpr hscalar)
  apply LinearIndependent.of_comp closedMap
  simpa [Function.comp_def, hmatch] using hw

/-- The minimal detection certificate uses only the two sewing comparisons
for the empty filling and the first paired torus. -/
theorem paired_torus_and_vacuum_independent [Nontrivial A]
    (q b x₀ : k) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (includeConic : RatFunc k →ₐ[k] E) (realize : A →ₐ[k] E)
    (trace : A) (hchart : realize trace = includeConic (MatchedTrace.x q b x₀ ^ 2))
    (closedMap : H →ₗ[k] W) (scalarMap : A →ₗ[k] W)
    (hscalar : Function.Injective scalarMap) (classes : Fin 2 → H)
    (hvacuum : closedMap (classes 1) = scalarMap 1)
    (htorus : closedMap (classes 0) = scalarMap trace) :
    LinearIndependent k classes := by
  apply TracePair.detected_pair_of_nonscalar classes closedMap scalarMap hscalar trace _ hvacuum htorus
  intro a ha
  have hs : includeConic (algebraMap k (RatFunc k) a) =
      includeConic (MatchedTrace.x q b x₀ ^ 2) := by
    rw [← hchart, ← ha]
    simp [Algebra.smul_def]
    exact includeConic.commutes a
  have ht := (MatchedTrace.x_transcendental q b x₀ hq hd).pow (by decide : 0 < 2)
  exact ht ((includeConic.injective hs) ▸ isAlgebraic_algebraMap (x := a))

/-- Detection after extending coefficients gives independence of the ordinary
rational filling classes, via their rational-linear comparison map. -/
theorem ordinary_classes_independent {O I : Type*} [AddCommGroup O] [Module ℚ O]
    [CharZero k] [Module ℚ H] [IsScalarTower ℚ k H]
    (ordinary : I → O) (evaluate : O →ₗ[ℚ] H)
    (detected : LinearIndependent k (evaluate ∘ ordinary)) :
    LinearIndependent ℚ ordinary :=
  LinearIndependent.of_comp evaluate (detected.restrict_scalars' ℚ)

end ConicComparison

/-!
# A compact filling detected outside the vacuum line

This is an alternative route to the four-ball premise in ExoticFourTorus.lean.
The geometric inputs are named explicitly. The interior conclusion for a compact
ball embedded in the standard sphere is the one discussed on page 4 of
Gompf, *Group actions, corks and exotic smoothings of R⁴*, arXiv:1705.06644.
The local evaluation hypothesis is the part of the ordinary skein lasagna
relation concerning a closed filling supported in one smooth coordinate ball.
-/

open scoped Manifold ContDiff Topology
open Set Metric
open FourTorusConstruction
open FourTorusConstruction.ExoticTorus.Source

namespace FourTorusConstruction.FillingDetection

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]

/-- One standard Euclidean interior contains every chosen compact support inside
the image of a finite-radius ball in a single smooth coordinate patch. -/
theorem engulf_compact (U : TopologicalSpace.Opens M) (K : Set U) (hK : IsCompact K)
    (e : Diffeomorph (𝓡 4) (𝓡 4) U E4 ∞) :
    ∃ (j : E4 → M) (r : ℝ), Function.Injective j ∧
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ j ∧ 0 < r ∧
      Subtype.val '' K ⊆ j '' ball 0 r := by
  let j : E4 → M := Subtype.val ∘ e.symm
  obtain ⟨r, hr⟩ := (hK.image e.continuous).isBounded.subset_ball 0
  refine ⟨j, max 1 r, Subtype.val_injective.comp e.symm.injective, ?_, ?_, ?_⟩
  · intro x
    exact (e.symm.isLocalDiffeomorph x).comp (K := 𝓡 4) (P := M)
      (ExoticTorus.InvertedEnd.openInclusionLocal U (e.symm x))
  · exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨e a, ball_subset_ball (le_max_right _ _) (hr ⟨a, ha, rfl⟩), ?_⟩
    simp [j]

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A compact filling independent from the empty filling prevents its open
neighborhood from being diffeomorphic to standard Euclidean four-space. -/
theorem nonstandard_interior_of_filling (U : TopologicalSpace.Opens M)
    (K : Set U) (hK : IsCompact K) (vacuum filling : V)
    (detected : ¬ ∃ a : k, filling = a • vacuum)
    (localEvaluation : ∀ (j : E4 → M) (r : ℝ), Function.Injective j →
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ j → 0 < r →
      Subtype.val '' K ⊆ j '' ball 0 r → ∃ a : k, filling = a • vacuum) :
    ¬ Nonempty (Diffeomorph (𝓡 4) (𝓡 4) U E4 ∞) := by
  rintro ⟨e⟩
  obtain ⟨j, r, hj, hd, hr, cover⟩ := engulf_compact U K hK e
  exact detected (localEvaluation j r hj hd hr cover)

variable [T2Space M] [IsManifold (𝓡 4) ∞ M]

/-- A two-class test gives the exotic torus, provided the standard-interior
theorem is available for smooth embeddings of this ball and the indicated
classes have their asserted geometry and evaluation. -/
theorem exotic_torus_of_detected_filling (φ : Coordinate M) (hc : Disk ⊆ φ.target)
    (toDisk : core φ ≃ₜ Disk)
    (boundary : ∀ a : core φ, (a : M) ∈ disk φ ↔ ‖(toDisk a : E4)‖ = 1)
    [ChartedSpace (EuclideanHalfSpace 4) (core φ)]
    (smoothInclusion : CompactCoreTransfer.SmoothEmbeddingInto (I := 𝓡∂ 4)
      (Subtype.val : core φ → M))
    (K : Set (⟨(disk φ)ᶜ, (disk_closed φ hc).isOpen_compl⟩ : TopologicalSpace.Opens M))
    (hK : IsCompact K) (vacuum filling : V)
    (detected : ¬ ∃ a : k, filling = a • vacuum)
    (localEvaluation : ∀ (j : E4 → M) (r : ℝ), Function.Injective j →
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ j → 0 < r →
      Subtype.val '' K ⊆ j '' ball 0 r → ∃ a : k, filling = a • vacuum)
    (standardInterior : (∃ f : core φ → CompactCoreTransfer.StdSphere,
      CompactCoreTransfer.SmoothEmbeddingInto (I := 𝓡∂ 4) f) →
      Nonempty (Diffeomorph (𝓡 4) (𝓡 4)
        (⟨(disk φ)ᶜ, (disk_closed φ hc).isOpen_compl⟩ : TopologicalSpace.Opens M) E4 ∞)) :
    OMA.S_mo_133797.ExoticFourTorus := by
  apply exotic_four_torus_of_coordinate_core φ hc toDisk boundary smoothInclusion
  intro embedded
  exact nonstandard_interior_of_filling _ K hK vacuum filling detected localEvaluation
    (standardInterior embedded)

end FourTorusConstruction.FillingDetection

open Polynomial
namespace FourTorusConstruction.FillingDetection

variable {k A E H W : Type*} [Field k] [CommRing A] [Algebra k A]
  [Field E] [Algebra k E] [AddCommGroup H] [Module k H]
  [AddCommGroup W] [Module k W]

/-- The first two comparisons suffice: the vacuum maps to the unit and the
oppositely oriented pair maps to the squared trace. This conclusion relies
on those two geometric comparisons in addition to the scalar calculation. -/
theorem two_comparisons_detect (q b x₀ : k) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (includeConic : RatFunc k →ₐ[k] E) (realize : A →ₐ[k] E)
    (trace : A) (hchart : realize trace = includeConic (MatchedTrace.x q b x₀ ^ 2))
    (closedMap : H →ₗ[k] W) (scalarMap : A →ₗ[k] W)
    (injectiveScalars : Function.Injective scalarMap) (vacuum pair : H)
    (hv : closedMap vacuum = scalarMap 1) (hf : closedMap pair = scalarMap trace) :
    ¬ ∃ a : k, pair = a • vacuum := by
  rintro ⟨a, ha⟩
  have scalar : trace = a • (1 : A) := injectiveScalars (by
    rw [← hf, ha, map_smul, hv, map_smul])
  have at_conic : MatchedTrace.x q b x₀ ^ 2 = algebraMap k (RatFunc k) a := by
    apply includeConic.injective
    change includeConic (MatchedTrace.x q b x₀ ^ 2) = includeConic (algebraMap k (RatFunc k) a)
    rw [← hchart, scalar, Algebra.smul_def]
    simp
    exact (includeConic.commutes a).symm
  have polyEq : (X : k[X]) = C a := (MatchedTrace.polygon_zero_detects q b x₀ hq hd) (by
    simpa using at_conic)
  have wrong := congrArg (fun p : k[X] => p.coeff 1) polyEq
  simp at wrong

open scoped Manifold ContDiff Topology
open Set Metric FourTorusConstruction.ExoticTorus.Source

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [T2Space M] [IsManifold (𝓡 4) ∞ M]

/-- Conditional path from the two matched evaluations to the four-torus.
The two comparison identities, geometric evaluation on balls, and the theorem
on the interior of an embedded compact ball are explicit hypotheses. -/
theorem exotic_torus_of_two_trace_values (φ : Coordinate M) (hc : Disk ⊆ φ.target)
    (toDisk : core φ ≃ₜ Disk)
    (boundary : ∀ a : core φ, (a : M) ∈ disk φ ↔ ‖(toDisk a : E4)‖ = 1)
    [ChartedSpace (EuclideanHalfSpace 4) (core φ)]
    (smoothInclusion : CompactCoreTransfer.SmoothEmbeddingInto (I := 𝓡∂ 4)
      (Subtype.val : core φ → M))
    (K : Set (⟨(disk φ)ᶜ, (disk_closed φ hc).isOpen_compl⟩ : TopologicalSpace.Opens M))
    (hK : IsCompact K) (vacuum filling : H)
    (q b x₀ : k) (hq : q ≠ 0) (hd : q - q⁻¹ ≠ 0)
    (includeConic : RatFunc k →ₐ[k] E) (realize : A →ₐ[k] E)
    (trace : A) (hchart : realize trace = includeConic (MatchedTrace.x q b x₀ ^ 2))
    (closedMap : H →ₗ[k] W) (scalarMap : A →ₗ[k] W)
    (injectiveScalars : Function.Injective scalarMap)
    (hv : closedMap vacuum = scalarMap 1) (hf : closedMap filling = scalarMap trace)
    (localEvaluation : ∀ (j : E4 → M) (r : ℝ), Function.Injective j →
      IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ j → 0 < r →
      Subtype.val '' K ⊆ j '' ball 0 r → ∃ a : k, filling = a • vacuum)
    (standardInterior : (∃ f : core φ → CompactCoreTransfer.StdSphere,
      CompactCoreTransfer.SmoothEmbeddingInto (I := 𝓡∂ 4) f) →
      Nonempty (Diffeomorph (𝓡 4) (𝓡 4)
        (⟨(disk φ)ᶜ, (disk_closed φ hc).isOpen_compl⟩ : TopologicalSpace.Opens M) E4 ∞)) :
    OMA.S_mo_133797.ExoticFourTorus := by
  exact exotic_torus_of_detected_filling φ hc toDisk boundary smoothInclusion K hK
    vacuum filling
    (two_comparisons_detect q b x₀ hq hd includeConic realize trace hchart
      closedMap scalarMap injectiveScalars vacuum filling hv hf)
    localEvaluation standardInterior

end FourTorusConstruction.FillingDetection

#print axioms MatchedTrace.three_bar_detection
#print axioms FourTorusConstruction.FillingDetection.exotic_torus_of_two_trace_values
