import DoubleTwist
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Ring.Parity
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-! # Characters of the crossing-circle satellite presentation

This module constructs characteristic-zero representations of the spliced
presentation for the smooth-four-sphere manuscript, Section 3. It verifies
the Wirtinger cap words, the signed Dehn filling and both peripheral seams.
The correspondence of the chosen tangle with the drawn link is topological
input. The reversed word after filling agrees with Anh T. Tran, Kodai
Mathematical Journal 41 (2018), Section 2.3.

Theorems `Satellite.Crossing.satellite_of_curve` and
`Satellite.Crossing.prime_satellite_pin` realize the generic curve data
and the explicit periodic specializations, respectively.
`Satellite.Crossing.prime_peripheral_eigenvalues` gives simultaneous
peripheral eigenvalues and the value of the squared eigenvalue-gap ratio.
`Satellite.Crossing.companion_classification` gives the converse
irreducibility and cyclotomic trace dichotomy. -/

section

/-! The presentation and peripheral words in equation (3.1) of the Khovanov manuscript.
For odd `p` these are the two exceptional cores and the meridian and longitude of `T(2,p)`.
The declarations below concern the group specified by this presentation. -/

namespace Satellite.TorusKnot

inductive Generator where | axis | core
  deriving DecidableEq

def relators (p : ℕ) : Set (FreeGroup Generator) :=
  {(FreeGroup.of .axis) ^ p * ((FreeGroup.of .core) ^ (2 : ℕ))⁻¹}

abbrev GroupOf (p : ℕ) := PresentedGroup (relators p)

def r (p : ℕ) : GroupOf p := PresentedGroup.of .axis
def b (p : ℕ) : GroupOf p := PresentedGroup.of .core
def fiber (p : ℕ) := r p ^ p
def meridian (p : ℕ) := b p * (r p ^ ((p - 1) / 2))⁻¹
def longitude (p : ℕ) := fiber p * (meridian p ^ (2 * p))⁻¹

theorem rel (p : ℕ) : r p ^ p = b p ^ (2 : ℕ) := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relators p)
    (x := (FreeGroup.of Generator.axis) ^ p) (y := (FreeGroup.of Generator.core) ^ (2 : ℕ))
    (Set.mem_singleton _)
  simpa only [r, b, PresentedGroup.of, map_pow] using h

theorem longitude_mul_meridian_pow (p : ℕ) : longitude p * meridian p ^ (2 * p) = fiber p := by
  simp [longitude, mul_assoc]

variable {G : Type*} [Group G]

private def generatorMap (R B : G) : Generator → G | .axis => R | .core => B

/-- The representation on the presented group with the prescribed generator images. -/
def lift (p : ℕ) (R B : G) (h : R ^ p = B ^ (2 : ℕ)) : GroupOf p →* G :=
  PresentedGroup.toGroup (f := generatorMap R B) (by
    rintro w (rfl : w = _)
    simp [generatorMap, h])

@[simp] theorem lift_r (p : ℕ) (R B : G) (h : R ^ p = B ^ (2 : ℕ)) :
    lift p R B h (r p) = R := PresentedGroup.toGroup.of _

@[simp] theorem lift_b (p : ℕ) (R B : G) (h : R ^ p = B ^ (2 : ℕ)) :
    lift p R B h (b p) = B := PresentedGroup.toGroup.of _

@[ext] theorem hom_ext {p : ℕ} {φ ψ : GroupOf p →* G}
    (hr : φ (r p) = ψ (r p)) (hb : φ (b p) = ψ (b p)) : φ = ψ := by
  apply PresentedGroup.ext
  intro x
  cases x
  · exact hr
  · exact hb

@[simp] theorem lift_meridian (p : ℕ) (R B : G) (h : R ^ p = B ^ (2 : ℕ)) :
    lift p R B h (meridian p) = B * (R ^ ((p - 1) / 2))⁻¹ := by
  simp [meridian]

@[simp] theorem lift_longitude (p : ℕ) (R B : G) (h : R ^ p = B ^ (2 : ℕ)) :
    lift p R B h (longitude p) = R ^ p * ((B * (R ^ ((p - 1) / 2))⁻¹) ^ (2 * p))⁻¹ := by
  simp [longitude, fiber]

end Satellite.TorusKnot

end

section

open Matrix
open scoped MatrixGroups
namespace Satellite.Companion

variable {K : Type*} [Field K]

noncomputable def axis (z : K) (hz : z ≠ 0) : SL(2,K) :=
  ⟨!![z,0;0,z⁻¹], by simp [det_fin_two_of, hz]⟩

noncomputable def other (d : K) : SL(2,K) :=
  ⟨!![d,1;-1-d^2,-d], by rw [det_fin_two_of]; ring⟩

lemma axis_pow (z : K) (hz : z ≠ 0) (n : ℕ) :
    ((axis z hz)^n).1 = !![z^n,0;0,(z^n)⁻¹] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, SpecialLinearGroup.coe_mul, ih]
    simp [axis, pow_succ, mul_comm]

lemma other_sq (d : K) : (other d)^2 = -1 := by
  apply Subtype.ext
  rw [pow_two, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
  change !![d,1;-1-d^2,-d] * !![d,1;-1-d^2,-d] = -(1 : Matrix (Fin 2) (Fin 2) K)
  rw [mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma axis_fiber {z : K} (hz : z ≠ 0) {p : ℕ} (hp : z^p = -1) :
    (axis z hz)^p = -1 := by
  apply Subtype.ext
  rw [axis_pow, hp, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma meridian_trace (z d : K) (hz : z ≠ 0) (m : ℕ) :
    ((other d)*((axis z hz)^m)⁻¹).1.trace = d * ((z^m)⁻¹ - z^m) := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, axis_pow, adjugate_fin_two_of]
  change (!![d,1;-1-d^2,-d] * _).trace = _
  rw [mul_fin_two, trace_fin_two_of]
  ring

/-- Nonzero determinant of the additive commutator certifies that the two exceptional
cores cannot have a common eigenline, even after extending the scalar field. -/
lemma additive_commutator_det (z d : K) (hz : z ≠ 0) :
    ((axis z hz).1*(other d).1-(other d).1*(axis z hz).1).det =
      -(z-z⁻¹)^2 * (1+d^2) := by
  simp [axis, other, det_fin_two]
  ring

lemma no_common_eigenvector {A B : Matrix (Fin 2) (Fin 2) K}
    (hc : (A*B-B*A).det ≠ 0) (v : Fin 2 → K) (a b : K)
    (hA : A *ᵥ v = a • v) (hB : B *ᵥ v = b • v) : v = 0 := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det (A*B-B*A)).mpr (isUnit_iff_ne_zero.mpr hc))
  simp [sub_mulVec, ← mulVec_mulVec, mulVec_smul, hA, hB, smul_smul, mul_comm]

lemma possible_axis {z : K} {p m : ℕ} (hm : 0 < m) (hp : p = 2*m+1)
    (hz : IsPrimitiveRoot z (2*p)) :
    z ≠ 0 ∧ z^p = -1 ∧ z-z⁻¹ ≠ 0 ∧ (z^m)⁻¹-z^m ≠ 0 := by
  have hp0 : p ≠ 0 := by omega
  have h2p : 2*p ≠ 0 := by omega
  have hn : z ≠ 0 := hz.ne_zero h2p
  have hpneq : z^p ≠ 1 := fun h ↦
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) ((hz.pow_eq_one_iff_dvd p).mp h)
  have hs : (z^p)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, hz.pow_eq_one]
  have hpneg := (sq_eq_one_iff.mp hs).resolve_left hpneq
  have nottwo (n : ℕ) (hnpos : 0 < 2*n) (hnlt : 2*n < 2*p) : (z^n)⁻¹ ≠ z^n := by
    intro e
    have hh : z^(2*n) = 1 := by
      rw [Nat.mul_comm, pow_mul, pow_two]
      nth_rewrite 1 [← e]
      exact inv_mul_cancel₀ (pow_ne_zero _ hn)
    exact (Nat.not_dvd_of_pos_of_lt hnpos hnlt) ((hz.pow_eq_one_iff_dvd _).mp hh)
  refine ⟨hn,hpneg,sub_ne_zero.mpr ?_, sub_ne_zero.mpr (nottwo m (by omega) (by omega))⟩
  simpa using (nottwo 1 (by omega) (by omega)).symm

/-- With the axis eigenvalue chosen, every meridian trace outside the explicit
two-value exceptional locus occurs for an irreducible pair satisfying (3.1). -/
theorem prescribed_companion_matrices {p m : ℕ} (hm : 0<m) (hp : p=2*m+1)
    {z : K} (hz : IsPrimitiveRoot z (2*p)) (t : K)
    (ht : t^2 ≠ -((z^m)⁻¹-z^m)^2) :
    ∃ R B : SL(2,K), R^p = -1 ∧ B^2 = -1 ∧ R.1.trace = z+z⁻¹ ∧
      (B*(R^m)⁻¹).1.trace=t ∧ (R.1*B.1-B.1*R.1).det ≠ 0 := by
  obtain ⟨hn,hpneg,hsep,hD⟩ := possible_axis hm hp hz
  let D := (z^m)⁻¹-z^m
  let d := t/D
  refine ⟨axis z hn,other d,axis_fiber hn hpneg,other_sq d,?_,?_,?_⟩
  · simp [axis, trace_fin_two_of]
  · rw [meridian_trace]
    exact div_mul_cancel₀ _ hD
  · rw [additive_commutator_det]
    apply mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hsep))
    intro h
    apply ht
    change t^2 = -D^2
    have hnD : D ≠ 0 := hD
    change 1 + (t / D)^2 = 0 at h
    field_simp [hnD] at h
    linear_combination h

end Satellite.Companion

end

section

open Matrix
open scoped MatrixGroups
namespace Satellite.Companion

variable {K : Type*} [Field K]
open Satellite.TorusKnot

/-- The companion realizes the requested meridian trace and the axis trace, with
the preferred longitude and the regular fiber computed in the presented group. -/
theorem active_representation {p m : ℕ} (hm : 0<m) (hp : p=2*m+1)
    {z : K} (hz : IsPrimitiveRoot z (2*p)) (t : K)
    (ht : t^2 ≠ -((z^m)⁻¹-z^m)^2) :
    ∃ ρ : GroupOf p →* SL(2,K),
      ρ (fiber p) = -1 ∧ (ρ (r p)).1.trace = z+z⁻¹ ∧ (ρ (meridian p)).1.trace=t ∧
      ρ (longitude p) = (-1) * ((ρ (meridian p))^(2*p))⁻¹ ∧
      ((ρ (r p)).1*(ρ (b p)).1-(ρ (b p)).1*(ρ (r p)).1).det ≠ 0 := by
  obtain ⟨R,B,hr,hb,htr,hmer,hc⟩ := prescribed_companion_matrices hm hp hz t ht
  have hm' : (p-1)/2=m := by omega
  let ρ := lift p R B (hr.trans hb.symm)
  refine ⟨ρ, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ρ, fiber] using hr
  · simpa [ρ] using htr
  · simpa [ρ,hm'] using hmer
  · simp [ρ,hr]
  · simpa [ρ] using hc

/-- For each odd p greater than one there is such a representation over an algebraically
closed field of characteristic zero. Zero is always an allowable meridian trace. -/
theorem exists_active {p m : ℕ} (hm : 0<m) (hp : p=2*m+1) [CharZero K] [IsAlgClosed K] :
    ∃ (z : K) (ρ : GroupOf p →* SL(2,K)), IsPrimitiveRoot z (2*p) ∧
      ρ (fiber p) = -1 ∧ (ρ (r p)).1.trace = z+z⁻¹ ∧ (ρ (meridian p)).1.trace=0 ∧
      ρ (longitude p) = (-1) * ((ρ (meridian p))^(2*p))⁻¹ ∧
      ((ρ (r p)).1*(ρ (b p)).1-(ρ (b p)).1*(ρ (r p)).1).det ≠ 0 := by
  have hnp : 2*p ≠ 0 := by omega
  have : NeZero ((2*p : ℕ) : K) := ⟨by exact_mod_cast hnp⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (2*p)
  obtain ⟨_,_,_,hD⟩ := possible_axis hm hp hz
  have h0 : (0 : K)^2 ≠ -((z^m)⁻¹-z^m)^2 := by simpa using hD
  obtain ⟨ρ,hρ⟩ := active_representation hm hp hz 0 h0
  exact ⟨z,ρ,hz,hρ⟩

end Satellite.Companion

end

section

open Matrix
open scoped MatrixGroups
namespace SatelliteConjugacy

private def companion {k : Type*} [Field k] (t : k) : SL(2,k) :=
  ⟨!![0, -1; 1, t], by simp [det_fin_two_of]⟩

/-- The cyclic basis formed by a vector and its image puts the matrix in companion form. -/
private lemma cyclicBasis {k : Type*} [Field k] (a b c d : k)
    (hd : a * d - b * c = 1) (ht : (a + d)^2 ≠ 4) :
    ∃ P : Matrix (Fin 2) (Fin 2) k, P.det ≠ 0 ∧
      !![a,b;c,d] * P = P * (companion (a+d)).1 := by
  obtain ⟨u,v,h⟩ : ∃ u v : k, u*(c*u+d*v) - (a*u+b*v)*v ≠ 0 := by
    by_cases hc : c = 0
    · by_cases hb : b = 0
      · refine ⟨1,1,?_⟩
        simp only [hb, hc, mul_one, one_mul, zero_add, add_zero, sub_ne_zero]
        intro hd'
        apply ht
        rw [hb,hc,hd'] at hd
        rw [hd']
        linear_combination 4 * hd
      · exact ⟨0,1,by simpa using hb⟩
    · exact ⟨1,0,by simpa using hc⟩
  refine ⟨!![u,a*u+b*v;v,c*u+d*v], by simpa only [det_fin_two_of] using h, ?_⟩
  change !![a,b;c,d] * !![u,a*u+b*v;v,c*u+d*v] =
    !![u,a*u+b*v;v,c*u+d*v] * !![0,-1;1,a+d]
  rw [mul_fin_two, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  all_goals first | (solve | ring) | (solve | linear_combination -u * hd) | linear_combination -v * hd

private theorem companion_form {k : Type*} [Field k] [IsAlgClosed k]
    (A : SL(2,k)) (ht : (trace A.1)^2 ≠ 4) :
    ∃ G : SL(2,k), A = G * companion (trace A.1) * G⁻¹ := by
  let a := A.1 0 0
  let b := A.1 0 1
  let c := A.1 1 0
  let d := A.1 1 1
  have hA : A.1 = !![a,b;c,d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have tr : trace A.1 = a+d := trace_fin_two _
  obtain ⟨P,hP,h⟩ := cyclicBasis a b c d (by simpa only [← det_fin_two_of, ← hA] using A.2)
    (by simpa only [← tr] using ht)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq P.det⁻¹ (by decide : 0 < 2)
  let G : SL(2,k) := ⟨s • P, by simp [hs, hP]⟩
  have comm : A*G = G * companion (trace A.1) := by
    apply Subtype.ext
    change A.1 * (s • P) = (s • P) * (companion (trace A.1)).1
    rw [Matrix.mul_smul, Matrix.smul_mul, tr, hA, h]
  exact ⟨G, (eq_mul_inv_iff_mul_eq.mpr comm)⟩

/-- Equal nonexceptional traces characterize conjugacy in SL₂ over an algebraically
closed field, with the conjugating matrix also of determinant one. -/
theorem conjugate_of_trace {k : Type*} [Field k] [IsAlgClosed k] (A B : SL(2,k))
    (ht : trace A.1 = trace B.1) (hreg : (trace A.1)^2 ≠ 4) :
    ∃ G : SL(2,k), G * A * G⁻¹ = B := by
  obtain ⟨P,hP⟩ := companion_form A hreg
  obtain ⟨Q,hQ⟩ := companion_form B (by simpa only [← ht] using hreg)
  refine ⟨Q*P⁻¹, ?_⟩
  rw [ht] at hP
  calc
    _ = (Q*P⁻¹) * (P*companion (trace B.1)*P⁻¹) * (Q*P⁻¹)⁻¹ := by nth_rw 1 [hP]
    _ = Q * companion (trace B.1) * Q⁻¹ := by simp [mul_assoc]
    _ = B := hQ.symm

end SatelliteConjugacy

end

section

open Matrix
open scoped MatrixGroups

namespace Satellite.Companion
open Satellite.TorusKnot

/-- Fix the meridian matrix itself, retaining the prescribed axis trace, longitude,
regular fiber, and nonzero determinant of the additive commutator. -/
theorem exact_peripheral {K : Type*} [Field K] [IsAlgClosed K]
    {p m : ℕ} (hm : 0 < m) (hp : p = 2*m+1)
    {z : K} (hz : IsPrimitiveRoot z (2*p)) (W : SL(2,K))
    (hreg : W.1.trace^2 ≠ 4) (ht : W.1.trace^2 ≠ -((z^m)⁻¹-z^m)^2) :
    ∃ ρ : GroupOf p →* SL(2,K), ρ (meridian p) = W ∧
      ρ (longitude p) = (-1) * (W^(2*p))⁻¹ ∧
      (ρ (r p)).1.trace = z+z⁻¹ ∧ ρ (fiber p) = -1 ∧
      ((ρ (r p)).1*(ρ (b p)).1-(ρ (b p)).1*(ρ (r p)).1).det ≠ 0 := by
  obtain ⟨σ,hf,hr,hmer,_,hnc⟩ := active_representation hm hp hz W.1.trace ht
  obtain ⟨G,hG⟩ := SatelliteConjugacy.conjugate_of_trace (σ (meridian p)) W hmer
    (by rwa [hmer])
  let ρ := (MulAut.conj G).toMonoidHom.comp σ
  have mer : ρ (meridian p) = W := hG
  have fib : ρ (fiber p) = -1 := by
    change G * σ (fiber p) * G⁻¹ = -1
    simp [hf]
  have mat (g : GroupOf p) : (ρ g).1 = G.1*(σ g).1*(G⁻¹).1 := rfl
  have invG : (G⁻¹).1 * G.1 = 1 := congrArg Subtype.val (inv_mul_cancel G)
  refine ⟨ρ, mer, ?_, ?_, fib, ?_⟩
  · rw [longitude, map_mul, map_inv, map_pow, fib, mer]
  · rw [mat, trace_mul_cycle, invG, one_mul, hr]
  · have prod (x y : GroupOf p) :
        (ρ x).1 * (ρ y).1 = G.1 * ((σ x).1 * (σ y).1) * (G⁻¹).1 := by
      simpa only [map_mul, SpecialLinearGroup.coe_mul] using mat (x*y)
    rw [prod, prod, ← sub_mul, ← mul_sub, det_mul, det_mul, G.2, (G⁻¹).2, one_mul, mul_one]
    exact hnc

end Satellite.Companion

end

section

namespace Satellite.Splice
open Satellite.TorusKnot
open scoped Monoid.Coprod

variable {P G : Type*} [Group P] [Group G]

/-- In the active satellite the pattern-side meridian and longitude are identified,
respectively, with the companion longitude and meridian. -/
def seamRelators (p : ℕ) (mer lng : P) : Set (P ∗ GroupOf p) :=
  {Monoid.Coprod.inl mer * (Monoid.Coprod.inr (longitude p))⁻¹,
   Monoid.Coprod.inl lng * (Monoid.Coprod.inr (meridian p))⁻¹}

abbrev SplicedGroup (p : ℕ) (mer lng : P) :=
  (P ∗ GroupOf p) ⧸ Subgroup.normalClosure (seamRelators p mer lng)

def pattern (p : ℕ) (mer lng : P) : P →* SplicedGroup p mer lng :=
  (QuotientGroup.mk' _).comp Monoid.Coprod.inl

def companion (p : ℕ) (mer lng : P) : GroupOf p →* SplicedGroup p mer lng :=
  (QuotientGroup.mk' _).comp Monoid.Coprod.inr

/-- Descent from the free product to the group defined by the two actual seam equations. -/
def sew (p : ℕ) (mer lng : P) (φ : P →* G) (ρ : GroupOf p →* G)
    (hm : φ mer = ρ (longitude p)) (hl : φ lng = ρ (meridian p)) :
    SplicedGroup p mer lng →* G :=
  QuotientGroup.lift _ (Monoid.Coprod.lift φ ρ) (Subgroup.normalClosure_le_normal (by
    rintro w (rfl | hw)
    · simp [hm, MonoidHom.mem_ker]
    · obtain rfl : w = _ := hw
      simp [hl, MonoidHom.mem_ker]))

@[simp] theorem sew_pattern (p : ℕ) (mer lng : P) (φ : P →* G) (ρ : GroupOf p →* G)
    (hm hl) (g : P) :
    sew p mer lng φ ρ hm hl (pattern p mer lng g) = φ g := rfl

@[simp] theorem sew_companion (p : ℕ) (mer lng : P) (φ : P →* G) (ρ : GroupOf p →* G)
    (hm hl) (g : GroupOf p) :
    sew p mer lng φ ρ hm hl (companion p mer lng g) = ρ g := rfl

end Satellite.Splice

end

section

open Matrix
open scoped MatrixGroups
namespace Satellite.Splice

variable {P K : Type*} [Group P] [Field K]

/-- The scalar character of the two signs in the special linear group. -/
def scalarSign (u : ℤˣ) : SL(2,K) := if u = 1 then 1 else -1

lemma scalarSign_one : scalarSign (K := K) 1 = 1 := by simp [scalarSign]
lemma scalarSign_neg : scalarSign (K := K) (-1) = -1 := by
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  simp [scalarSign, hn]

/-- Undo the link sign change used before the double-twist filling. -/
def twist (χ : P →* ℤˣ) (F : P →* SL(2,K)) : P →* SL(2,K) where
  toFun g := scalarSign (χ g) * F g
  map_one' := by simp [scalarSign]
  map_mul' g g' := by
    rw [map_mul, map_mul]
    obtain h | h := Int.units_eq_one_or (χ g) <;>
      obtain h' | h' := Int.units_eq_one_or (χ g') <;>
      simp [h, h', scalarSign_one, scalarSign_neg]

/-- Dehn filling the crossing boundary imposes mer * lng^(2p) = 1 in the convention
in which the untwisted link representation has mer = lng^(-2p). -/
abbrev Filled (p : ℕ) (mer lng : P) :=
  P ⧸ Subgroup.normalClosure ({mer*lng^(2*p)} : Set P)

def fill (p : ℕ) (mer lng : P) : P →* Filled p mer lng := QuotientGroup.mk' _

lemma fill_seam (p : ℕ) (mer lng : P) :
    fill p mer lng mer=(fill p mer lng lng^(2*p))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_pow, ← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.subset_normalClosure (Set.mem_singleton _)

/-- An active representation of the splice extending the signed filled-pattern
representation. The first-component meridian and preferred longitude may be read
on the pattern because every element of positive sign retains its value. -/
theorem signed_filling_extends [IsAlgClosed K] {p m : ℕ} (hm : 0<m) (hp : p=2*m+1)
    (mer lng : P) (χ : P →* ℤˣ) (hmer : χ mer = -1) (hlng : χ lng = 1)
    (F : Filled p mer lng →* SL(2,K)) {z : K} (hz : IsPrimitiveRoot z (2*p))
    (hreg : (F (fill p mer lng lng)).1.trace^2 ≠ 4)
    (hgood : (F (fill p mer lng lng)).1.trace^2 ≠ -((z^m)⁻¹-z^m)^2) :
    ∃ Ψ : SplicedGroup p mer lng →* SL(2,K),
      (∀ g : P, Ψ (pattern p mer lng g) = scalarSign (χ g) * F (fill p mer lng g)) ∧
      Ψ (companion p mer lng (TorusKnot.meridian p)) = F (fill p mer lng lng) ∧
      Ψ (companion p mer lng (TorusKnot.longitude p)) = -((F (fill p mer lng lng))^(2*p))⁻¹ ∧
      (Ψ (companion p mer lng (TorusKnot.r p))).1.trace = z+z⁻¹ ∧
      (Ψ (companion p mer lng (TorusKnot.fiber p))) = -1 ∧
      ∀ g : P, χ g = 1 → Ψ (pattern p mer lng g) = F (fill p mer lng g) := by
  let f := F.comp (fill p mer lng)
  let φ := twist χ f
  let W := f lng
  obtain ⟨ρ,hM,hL,haxis,hfiber,_⟩ := Companion.exact_peripheral hm hp hz W hreg hgood
  have atlng : φ lng = W := by simp [φ,twist,hlng,scalarSign_one,W]
  have atmer : φ mer = -((W^(2*p))⁻¹) := by
    have fn := congrArg F (fill_seam p mer lng)
    simp only [map_inv, map_pow] at fn
    simp [φ,twist,f,hmer,scalarSign_neg,fn,W]
  have seam₁ : φ mer = ρ (TorusKnot.longitude p) := by simpa [hL] using atmer
  have seam₂ : φ lng = ρ (TorusKnot.meridian p) := atlng.trans hM.symm
  refine ⟨sew p mer lng φ ρ seam₁ seam₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g; rfl
  · simpa [W,f] using hM
  · simpa [W,f] using hL
  · simpa using haxis
  · simpa using hfiber
  · intro g hg
    simp [φ,twist,scalarSign_one,hg,f]

end Satellite.Splice

end

section

/-! Presentations for the crossing-circle tangle in Figure 4 of the Khovanov manuscript.
The meridian j conjugates the two outgoing meridians enclosed by the crossing circle.
The two boundary annuli identify the common boundary word before and after this
conjugation. The following calculations verify both bottom caps and the surgery relation. -/
open scoped MatrixGroups
namespace Satellite.Crossing

variable {G : Type*} [Group G]

def twistWord (u v : G) := (v*u⁻¹)^2*(v⁻¹*u)^2

def middleTwist (u v : G) := (u⁻¹*v)^2

def second (u v : G) := middleTwist u v*u⁻¹*(middleTwist u v)⁻¹

def third (u v : G) := middleTwist u v*v*(middleTwist u v)⁻¹

theorem enclosed_product (u v : G) : u*second u v = twistWord u v := by
  unfold second middleTwist twistWord
  simp only [pow_two, mul_inv_rev, inv_inv]
  group

theorem all_strands (u v : G) : u*second u v*third u v*v⁻¹=1 := by
  unfold second third middleTwist
  simp only [pow_two, mul_inv_rev, inv_inv]
  group

/-- Keeping the annulus relation and cap 14 is equivalent to keeping both caps,
since the four strand labels before inserting the crossing circle have product one. -/
theorem two_caps (u v j : G) (h : j*u*j⁻¹=v) :
    Commute j (twistWord u v) ↔ (j*second u v*j⁻¹)*third u v=1 := by
  have htotal := all_strands u v
  have hid : (j*u*j⁻¹)*(j*second u v*j⁻¹) = j*twistWord u v*j⁻¹ := by
    rw [← enclosed_product]; group
  have htot : u*second u v = v*(third u v)⁻¹ := by
    have e := (mul_inv_eq_one.mp htotal)
    exact eq_mul_inv_of_mul_eq e
  constructor
  · intro hcomm
    have hconj : j*twistWord u v*j⁻¹ = twistWord u v := by rw [hcomm.eq]; group
    rw [hconj,← enclosed_product,htot,h] at hid
    have hh := mul_left_cancel hid
    rw [hh]; group
  · intro hcap
    have hsec : j*second u v*j⁻¹=(third u v)⁻¹ := eq_inv_of_mul_eq_one_left hcap
    have hk : j*twistWord u v*j⁻¹=twistWord u v := by
      rw [← hid, h, hsec, ← enclosed_product, htot]
    exact mul_inv_eq_iff_eq_mul.mp hk

inductive Gen | u | v | j deriving DecidableEq

def rels : Set (FreeGroup Gen) :=
  let u := FreeGroup.of Gen.u
  let v := FreeGroup.of Gen.v
  let j := FreeGroup.of Gen.j
  let w := twistWord u v
  {j*u*j⁻¹*v⁻¹, j*w*j⁻¹*w⁻¹}

abbrev PatternGroup := PresentedGroup rels

def u : PatternGroup := PresentedGroup.of Gen.u
def v : PatternGroup := PresentedGroup.of Gen.v
def j : PatternGroup := PresentedGroup.of Gen.j
def w : PatternGroup := twistWord u v

private def values (U V J : G) : Gen → G | .u => U | .v => V | .j => J

lemma map_twist {H : Type*} [Group H] (f : G →* H) (U V : G) :
    f (twistWord U V) = twistWord (f U) (f V) := by simp [twistWord]

def lift (U V J : G) (cap : J*U*J⁻¹=V) (ann : Commute J (twistWord U V)) :
    PatternGroup →* G :=
  PresentedGroup.toGroup (f := values U V J) (by
    rintro s (rfl | hs)
    · simp [values, cap]
    · obtain rfl : s = _ := hs
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, values, map_twist]
      rw [ann.eq]
      group)

@[simp] lemma lift_u (U V J : G) (cap ann) : lift U V J cap ann u = U := PresentedGroup.toGroup.of _
@[simp] lemma lift_v (U V J : G) (cap ann) : lift U V J cap ann v = V := PresentedGroup.toGroup.of _
@[simp] lemma lift_j (U V J : G) (cap ann) : lift U V J cap ann j = J := PresentedGroup.toGroup.of _
@[simp] lemma lift_w (U V J : G) (cap ann) :
    lift U V J cap ann w = twistWord U V := by simp [w, map_twist]

/-- The sign is positive on the two original meridians and on the disk boundary word,
and negative on the crossing meridian. -/
def sign : PatternGroup →* ℤˣ :=
  lift 1 1 (-1) (by simp) (by simp [twistWord, Commute])

@[simp] lemma sign_j : sign j = -1 := lift_j ..
@[simp] lemma sign_u : sign u = 1 := lift_u ..
@[simp] lemma sign_v : sign v = 1 := lift_v ..
@[simp] lemma sign_w : sign w = 1 := by simp [w,twistWord]

/-- With lng = w, filling j * w^(2p) kills j in favor of the signed exponent −2p. -/
def filledLift (p : ℕ) (U V : G)
    (cap : ((twistWord U V)^(2*p))⁻¹*U*(((twistWord U V)^(2*p))⁻¹)⁻¹=V) :
    Splice.Filled p j w →* G := by
  let W := twistWord U V
  let J := (W^(2*p))⁻¹
  have hcomm : Commute J W := ((Commute.refl W).pow_left (2*p)).inv_left
  let f := lift U V J cap hcomm
  refine QuotientGroup.lift _ f (Subgroup.normalClosure_le_normal ?_)
  rintro x (rfl : x = _)
  change f (j*w^(2*p)) = 1
  simp [f,J,W]

@[simp] lemma filled_u (p : ℕ) (U V : G) (cap) :
    filledLift p U V cap (Splice.fill p j w u)=U := by
  change lift U V _ cap (((Commute.refl (twistWord U V)).pow_left (2*p)).inv_left) u = _
  exact lift_u ..

@[simp] lemma filled_v (p : ℕ) (U V : G) (cap) :
    filledLift p U V cap (Splice.fill p j w v)=V := by
  change lift U V _ cap (((Commute.refl (twistWord U V)).pow_left (2*p)).inv_left) v = _
  exact lift_v ..

@[simp] lemma filled_w (p : ℕ) (U V : G) (cap) :
    filledLift p U V cap (Splice.fill p j w w)=twistWord U V := by
  change lift U V _ cap (((Commute.refl (twistWord U V)).pow_left (2*p)).inv_left) w = _
  exact lift_w ..

end Satellite.Crossing

end

section

namespace Satellite.TorusKnot

variable {G : Type*} [Group G]

/-- The regular fiber commutes with both exceptional cores. -/
theorem fiber_commute_r (p : ℕ) : Commute (fiber p) (r p) := (Commute.refl _).pow_left p

theorem fiber_commute_b (p : ℕ) : Commute (fiber p) (b p) := by
  unfold fiber
  rw [rel p]
  exact (Commute.refl _).pow_left 2

/-- The two peripheral elements commute, intrinsically in the presented group. -/
theorem commute_meridian_longitude (p : ℕ) : Commute (meridian p) (longitude p) := by
  have hf : Commute (fiber p) (meridian p) :=
    (fiber_commute_b p).mul_right (((fiber_commute_r p).pow_right _).inv_right)
  exact hf.symm.mul_right (((Commute.refl (meridian p)).pow_right _).inv_right)

/-- On a commuting image of the two generators, the image of the braid axis is
exactly the square of the image of the meridian. -/
theorem axis_eq_meridian_sq_of_commute {p : ℕ} (odd : Odd p) (φ : GroupOf p →* G)
    (hc : Commute (φ (b p)) (φ (r p))) : φ (r p) = φ (meridian p) ^ (2 : ℕ) := by
  let k := (p - 1) / 2
  have hp : p = 1 + k * 2 := by obtain ⟨x, hx⟩ := odd; dsimp [k]; omega
  have hb : φ (b p) ^ (2 : ℕ) = φ (r p) ^ p := by simpa using congrArg φ (rel p).symm
  have comm := (hc.pow_right k).inv_right
  change φ (r p) = φ (b p * (r p ^ k)⁻¹) ^ (2 : ℕ)
  rw [map_mul, map_inv, map_pow, comm.mul_pow, hb, inv_pow, ← pow_mul]
  rw [congrArg (fun n : ℕ ↦ φ (r p) ^ n) hp, pow_add, pow_one]
  simp [mul_assoc]

/-- An abelian restriction to the knot group kills its preferred longitude. -/
theorem longitude_eq_one_of_commute {p : ℕ} (odd : Odd p) (φ : GroupOf p →* G)
    (hc : Commute (φ (b p)) (φ (r p))) : φ (longitude p) = 1 := by
  rw [longitude, fiber, map_mul, map_inv, map_pow, map_pow,
    axis_eq_meridian_sq_of_commute odd φ hc, ← pow_mul, mul_inv_cancel]

/-- The meridian normally generates the torus-knot group: killing the meridian in any
group representation kills the entire representation. -/
theorem trivial_of_meridian_eq_one {p : ℕ} (odd : Odd p) (φ : GroupOf p →* G)
    (hm : φ (meridian p) = 1) : φ = 1 := by
  have h := hm
  rw [meridian, map_mul, map_inv, map_pow, mul_inv_eq_one] at h
  have hc : Commute (φ (b p)) (φ (r p)) := h ▸ (Commute.refl _).pow_left _
  have hr := axis_eq_meridian_sq_of_commute odd φ hc
  rw [hm, one_pow] at hr
  apply hom_ext
  · exact hr
  · simpa [hr] using h

end Satellite.TorusKnot

end

section

open Matrix
open scoped MatrixGroups

namespace Satellite.TorusKnot

/-- The other exceptional core in a commuting image of the group. -/
theorem core_eq_meridian_pow_of_commute {G : Type*} [Group G] {p : ℕ} (odd : Odd p)
    (φ : GroupOf p →* G) (hc : Commute (φ (b p)) (φ (r p))) :
    φ (b p) = φ (meridian p) ^ p := by
  let k := (p - 1) / 2
  have hp : 1 + 2 * k = p := by obtain ⟨x, hx⟩ := odd; dsimp [k]; omega
  have hb : φ (b p) = φ (meridian p) * φ (r p) ^ k := by simp [meridian, k, mul_assoc]
  calc
    φ (b p) = φ (meridian p) * φ (r p) ^ k := hb
    _ = φ (meridian p) ^ (1 + 2 * k) := by
      rw [pow_add, pow_one, pow_mul, axis_eq_meridian_sq_of_commute odd φ hc]
    _ = φ (meridian p) ^ p := congrArg (fun n : ℕ ↦ φ (meridian p) ^ n) hp

variable {k : Type*} [Field k] {p : ℕ}

private def diagonalCharacter (φ : GroupOf p →* SL(2,k))
    (upp : ∀ x, (φ x).1 1 0 = 0) (i : Fin 2) : GroupOf p →* kˣ :=
  MonoidHom.toHomUnits <|
    { toFun := fun x ↦ (φ x).1 i i
      map_one' := by simp
      map_mul' := by
        intro x y
        fin_cases i <;> simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, upp] }

/-- An upper triangular special-linear representation of the presented knot group kills the
preferred longitude. The calculation works in arbitrary characteristic and uses only oddness. -/
theorem longitude_eq_one_of_upper (odd : Odd p) (φ : GroupOf p →* SL(2,k))
    (upp : ∀ x, (φ x).1 1 0 = 0) : φ (longitude p) = 1 := by
  let χ := diagonalCharacter φ upp
  have diagL (i : Fin 2) : (φ (longitude p)).1 i i = 1 :=
    congrArg (fun t : kˣ ↦ (t : k)) (longitude_eq_one_of_commute odd (χ i) (Commute.all _ _))
  have diagR (i : Fin 2) : (φ (r p)).1 i i = ((φ (meridian p)).1 i i) ^ (2 : ℕ) :=
    congrArg (fun t : kˣ ↦ (t : k)) (axis_eq_meridian_sq_of_commute odd (χ i) (Commute.all _ _))
  have diagB (i : Fin 2) : (φ (b p)).1 i i = ((φ (meridian p)).1 i i) ^ p :=
    congrArg (fun t : kˣ ↦ (t : k)) (core_eq_meridian_pow_of_commute odd (χ i) (Commute.all _ _))
  by_cases hm : (φ (meridian p)).1 0 0 = (φ (meridian p)).1 1 1
  · apply longitude_eq_one_of_commute odd φ
    have er : (φ (r p)).1 0 0 = (φ (r p)).1 1 1 := by rw [diagR, diagR, hm]
    have eb : (φ (b p)).1 0 0 = (φ (b p)).1 1 1 := by rw [diagB, diagB, hm]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, upp, er, eb] <;> ring
  · have co := (commute_meridian_longitude p).map φ
    have eq := congrArg (fun a : SL(2,k) ↦ a.1 0 1) co.eq
    simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, diagL,
      mul_one, one_mul] at eq
    have hz : (φ (longitude p)).1 0 1 = 0 := by
      apply (mul_eq_zero.mp (show ((φ (meridian p)).1 0 0 - (φ (meridian p)).1 1 1) *
        (φ (longitude p)).1 0 1 = 0 by linear_combination eq)).resolve_left (sub_ne_zero.mpr hm)
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hz, upp, diagL]

end Satellite.TorusKnot

end

section

open Matrix
open scoped MatrixGroups

namespace Satellite.TorusKnot

variable {k : Type*} [Field k]

/-- Cayley–Hamilton in determinant-one dimension two. -/
private theorem square_eq_trace_smul_sub_one (B : SL(2,k)) :
    B.1 ^ 2 = B.1.trace • B.1 - 1 := by
  have hd := B.2
  rw [det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination -hd | ring

/-- A noncommuting image of the torus-knot generators forces the image of the regular fiber
to be minus the identity, and forces the second exceptional core to be traceless. -/
theorem noncommuting_fiber {p : ℕ} (φ : GroupOf p →* SL(2,k))
    (nc : ¬ Commute (φ (b p)) (φ (r p))) :
    φ (fiber p) = -1 ∧ (φ (b p)).1.trace = 0 := by
  let B := φ (b p)
  let R := φ (r p)
  have hf : φ (fiber p) = B ^ (2 : ℕ) := by rw [fiber, rel p, map_pow]
  have comm := ((fiber_commute_r p).map φ).eq
  rw [hf] at comm
  have hc : B.1 ^ 2 * R.1 = R.1 * B.1 ^ 2 := by
    simpa [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_pow, R] using congrArg Subtype.val comm
  rw [square_eq_trace_smul_sub_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one] at hc
  have ht : B.1.trace = 0 := by
    by_contra hn
    apply nc
    apply Subtype.ext
    have h := congrArg (fun z : Matrix (Fin 2) (Fin 2) k ↦ B.1.trace⁻¹ • z) (sub_left_inj.mp hc)
    simpa [smul_smul, hn, R, B] using h
  refine ⟨?_, ht⟩
  rw [hf]
  apply Subtype.ext
  simp [SpecialLinearGroup.coe_pow, square_eq_trace_smul_sub_one, ht]

end Satellite.TorusKnot

end

section

open Matrix Polynomial
open scoped MatrixGroups Polynomial

namespace Satellite.TorusKnot

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- The squared braid-axis trace in any noncommuting representation lies in the active
cyclotomic set of the paper's Lemma 3.1. -/
theorem active_trace_spectrum {p : ℕ} (prime : Nat.Prime p) (reg : (p : k) ≠ 0)
    (φ : GroupOf p →* SL(2,k)) (nc : ¬ Commute (φ (b p)) (φ (r p))) :
    ∃ ξ : k, IsPrimitiveRoot ξ p ∧ (φ (r p)).1.trace ^ 2 = 2 + ξ + ξ⁻¹ := by
  let A := (φ (r p)).1
  have nonscalar : A ∉ (algebraMap k (Matrix (Fin 2) (Fin 2) k)).range := by
    rintro ⟨t, ht⟩
    apply nc
    apply Subtype.ext
    change (φ (b p)).1 * A = A * (φ (b p)).1
    rw [← ht]
    exact (Algebra.commutes t _).symm
  have integ : IsIntegral k A := ⟨A.charpoly, A.charpoly_monic, A.aeval_self_charpoly⟩
  have same : A.charpoly = minpoly k A :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic integ) A.charpoly_monic
      A.minpoly_dvd_charpoly (by simpa using (minpoly.two_le_natDegree_iff integ).2 nonscalar)
  have hpow : A ^ p = -1 := by
    have h := congrArg Subtype.val (noncommuting_fiber φ nc).1
    simpa [A, fiber, SpecialLinearGroup.coe_pow] using h
  have div : A.charpoly ∣ (X ^ p - C (-1 : k)) := by
    rw [same]
    apply minpoly.dvd
    simp [hpow]
  have sep : A.charpoly.Separable :=
    (separable_X_pow_sub_C (-1 : k) reg (neg_ne_zero.mpr one_ne_zero)).of_dvd div
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root A.charpoly (by simp)
  have zroot : z ^ p = -1 := by
    have hh := hz.dvd div
    have hh' : z ^ p + 1 = 0 := by simpa [IsRoot.def] using hh
    exact eq_neg_of_add_eq_zero_left hh'
  have nz : z ≠ 0 := by
    intro h
    simp [h, zero_pow prime.ne_zero] at zroot
  have detA : A.det = 1 := (φ (r p)).2
  have char : z ^ 2 - A.trace * z + 1 = 0 := by
    simpa [IsRoot.def, charpoly_fin_two, detA] using hz
  have tr : A.trace = z + z⁻¹ := by
    apply (mul_left_inj' nz).mp
    field_simp
    linear_combination -char
  have zm : z ^ 2 ≠ 1 := by
    intro h
    have inv : z⁻¹ = z := by apply inv_eq_of_mul_eq_one_right; simpa [pow_two] using h
    have fac : A.charpoly = (X - C z) * (X - C z) := by
      rw [charpoly_fin_two, detA, tr, inv]
      have ez : C z * C z = (1 : k[X]) := by rw [← C_mul]; simpa [pow_two] using congrArg (C : k → k[X]) h
      simp only [map_add, map_one]
      linear_combination -ez
    exact not_isUnit_X_sub_C z (isUnit_of_self_mul_dvd_separable sep (dvd_of_eq fac.symm))
  refine ⟨z ^ 2, isPrimitiveRoot_of_mem_nthRootsFinset prime ?_ zm, ?_⟩
  · apply (mem_nthRootsFinset prime.pos _).mpr
    rw [← pow_mul, Nat.mul_comm, pow_mul, zroot]
    norm_num
  · change A.trace ^ 2 = _
    rw [tr]
    field_simp
    ring

end Satellite.TorusKnot

end

section

namespace Satellite.Crossing

private def du (n : ℤ) : DoubleTwist.GroupOf n := PresentedGroup.of .u
private def dv (n : ℤ) : DoubleTwist.GroupOf n := PresentedGroup.of .v

private theorem double_cap (n : ℤ) :
    (twistWord (du n) (dv n))^n * du n * ((twistWord (du n) (dv n))^n)⁻¹ = dv n := by
  let u' := FreeGroup.of DoubleTwist.Generator.u
  let v' := FreeGroup.of DoubleTwist.Generator.v
  let g := (twistWord u' v')^n * u' * ((twistWord u' v')^n)⁻¹ * v'⁻¹
  have h := PresentedGroup.one_of_mem (rels := ({g} : Set _)) (Set.mem_singleton g)
  apply mul_inv_eq_one.mp
  simp only [g, map_mul, map_inv, map_zpow, map_twist] at h
  exact h

private theorem pattern_cap : j * u * j⁻¹ = v := by
  let U := FreeGroup.of Gen.u
  let V := FreeGroup.of Gen.v
  let J := FreeGroup.of Gen.j
  have h := PresentedGroup.one_of_mem (rels := rels) (x := J*U*J⁻¹*V⁻¹)
    (by exact Set.mem_insert _ _)
  apply mul_inv_eq_one.mp
  simpa only [map_mul, map_inv, j, u, v, PresentedGroup.of, U, V, J] using h

private def assignDouble {G : Type*} (U V : G) : DoubleTwist.Generator → G | .u => U | .v => V

def liftDouble {G : Type*} [Group G] (n : ℤ) (U V : G)
    (h : (twistWord U V)^n * U * ((twistWord U V)^n)⁻¹ = V) : DoubleTwist.GroupOf n →* G :=
  PresentedGroup.toGroup (f := assignDouble U V) (by
    rintro x (rfl : x = _)
    simpa [DoubleTwist.word, twistWord, assignDouble] using mul_inv_eq_one.mpr h)

@[simp] private lemma liftDouble_u {G : Type*} [Group G] (n : ℤ) (U V : G) (h) :
    liftDouble n U V h (du n) = U := PresentedGroup.toGroup.of _

@[simp] private lemma liftDouble_v {G : Type*} [Group G] (n : ℤ) (U V : G) (h) :
    liftDouble n U V h (dv n) = V := PresentedGroup.toGroup.of _

private abbrev exponent (p : ℕ) := -((2*p : ℕ) : ℤ)

private def forward (p : ℕ) : Splice.Filled p j w →* DoubleTwist.GroupOf (exponent p) :=
  filledLift p (du _) (dv _) (by simpa only [exponent, zpow_neg, zpow_natCast] using double_cap (exponent p))

private def backward (p : ℕ) : DoubleTwist.GroupOf (exponent p) →* Splice.Filled p j w :=
  liftDouble (exponent p) (Splice.fill p j w u) (Splice.fill p j w v) (by
    have he := congrArg (Splice.fill p j w) pattern_cap
    rw [map_mul, map_mul, map_inv, Splice.fill_seam] at he
    have hw : twistWord (Splice.fill p j w u) (Splice.fill p j w v) = Splice.fill p j w w := (map_twist _ u v).symm
    change _ ^ (-((2 * p : ℕ) : ℤ)) * _ * (_ ^ (-((2 * p : ℕ) : ℤ)))⁻¹ = _
    rw [zpow_neg, zpow_natCast, hw]
    exact he)

private theorem left_id (p : ℕ) : Function.LeftInverse (backward p) (forward p) := by
  let q := Splice.fill p j w
  let L := (backward p).comp (forward p)
  have hu : L (q u) = q u := by simp [L, q, backward, forward]
  have hv : L (q v) = q v := by simp [L, q, backward, forward]
  have hq : q w = twistWord (q u) (q v) := map_twist q u v
  have hw : L (q w) = q w := by rw [hq, map_twist, hu, hv]
  have hj : L (q j) = q j := by
    have eq : q j = ((q w)^(2*p))⁻¹ := Splice.fill_seam ..
    rw [eq, map_inv, map_pow, hw]
  have ext : L.comp q = q := by
    apply PresentedGroup.ext
    intro t
    cases t
    · exact hu
    · exact hv
    · exact hj
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  exact DFunLike.congr_fun ext y

private theorem right_id (p : ℕ) : Function.RightInverse (backward p) (forward p) := by
  have ext : (forward p).comp (backward p) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro t
    cases t
    · change forward p (backward p (du _)) = du _
      simp [backward, forward]
    · change forward p (backward p (dv _)) = dv _
      simp [backward, forward]
  exact fun x ↦ DFunLike.congr_fun ext x

/-- Dehn filling the crossing-circle presentation with the stated slope eliminates the
crossing generator and gives the double-twist presentation with twist number `−2p`. -/
def filledEquiv (p : ℕ) : Splice.Filled p j w ≃* DoubleTwist.GroupOf (-((2*p : ℕ) : ℤ)) where
  toFun := forward p
  invFun := backward p
  left_inv := left_id p
  right_inv := right_id p
  map_mul' := (forward p).map_mul

@[simp] theorem filledEquiv_u (p : ℕ) :
    filledEquiv p (Splice.fill p j w u) = PresentedGroup.of .u := by
  change forward p (Splice.fill p j w u) = du (exponent p)
  simp [forward]

@[simp] theorem filledEquiv_v (p : ℕ) :
    filledEquiv p (Splice.fill p j w v) = PresentedGroup.of .v := by
  change forward p (Splice.fill p j w v) = dv (exponent p)
  simp [forward]

@[simp] theorem filledEquiv_w (p : ℕ) : filledEquiv p (Splice.fill p j w w) =
    DoubleTwist.word (PresentedGroup.of .u) (PresentedGroup.of .v) := by
  change forward p (Splice.fill p j w w) = twistWord (du (exponent p)) (dv (exponent p))
  simp [forward]

end Satellite.Crossing

end

section

open Matrix
open scoped MatrixGroups Monoid.Coprod

namespace Satellite.Crossing

open TorusKnot Splice

private theorem capping_relation : j*u*j⁻¹ = v := by
  let U := FreeGroup.of Gen.u
  let V := FreeGroup.of Gen.v
  let J := FreeGroup.of Gen.j
  have h := PresentedGroup.one_of_mem (rels := rels) (x := J*U*J⁻¹*V⁻¹)
    (by exact Set.mem_insert _ _)
  apply mul_inv_eq_one.mp
  simpa only [map_mul, map_inv, j, u, v, PresentedGroup.of, U, V, J] using h

/-- Killing the meridian of the crossing circle kills its longitude in the pattern group. -/
theorem kill_crossing {G : Type*} [Group G] (f : PatternGroup →* G) (hj : f j = 1) : f w = 1 := by
  have huv := congrArg f capping_relation
  simp [hj] at huv
  rw [w, map_twist, twistWord, huv]
  simp

/-- Peripheral identifications for arbitrary representations of the splice quotient. -/
theorem crossing_seams (p : ℕ) : pattern p j w j = companion p j w (longitude p) ∧
    pattern p j w w = companion p j w (meridian p) := by
  let q := QuotientGroup.mk' (Subgroup.normalClosure (seamRelators p j w))
  let x := Monoid.Coprod.inl j * (Monoid.Coprod.inr (longitude p))⁻¹
  let y := Monoid.Coprod.inl w * (Monoid.Coprod.inr (meridian p))⁻¹
  have relx : q x = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_insert _ _))
  have rely : q y = 1 := (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  simp only [x, map_mul, map_inv, mul_inv_eq_one] at relx
  simp only [y, map_mul, map_inv, mul_inv_eq_one] at rely
  exact ⟨relx, rely⟩

/-- If the image of the companion longitude is trivial, the actual pattern and splice
relations force the entire companion representation to be trivial. -/
theorem trivial_companion_of_longitude {G : Type*} [Group G] {p : ℕ} (odd : Odd p)
    (Φ : SplicedGroup p j w →* G) (hl : Φ (companion p j w (longitude p)) = 1) :
    Φ.comp (companion p j w) = 1 := by
  have hm : Φ (pattern p j w j) = 1 := (congrArg Φ (crossing_seams p).1).trans hl
  have hw := kill_crossing (Φ.comp (pattern p j w)) hm
  exact trivial_of_meridian_eq_one odd _ ((congrArg Φ (crossing_seams p).2).symm.trans hw)

/-- Actual upper triangular companion images of the spliced knot group are trivial. -/
theorem triangular_companion_trivial {k : Type*} [Field k] {p : ℕ} (odd : Odd p)
    (Φ : SplicedGroup p j w →* SL(2,k))
    (upper : ∀ g, (Φ (companion p j w g)).1 1 0 = 0) : Φ.comp (companion p j w) = 1 :=
  trivial_companion_of_longitude odd Φ (longitude_eq_one_of_upper odd (Φ.comp (companion p j w)) upper)

/-- For a primitive pth root with p prime, the active squared trace cannot equal
its value on the trivial representation. -/
theorem active_trace_ne_four {k : Type*} [Field k] {p : ℕ} (prime : p.Prime) {ξ : k}
    (prim : IsPrimitiveRoot ξ p) : 2 + ξ + ξ⁻¹ ≠ 4 := by
  intro he
  have hn := prim.ne_zero prime.ne_zero
  have hmul := congrArg (fun a : k ↦ a * ξ) he
  have hz : (ξ - 1)^2 = 0 := by
    field_simp at hmul
    linear_combination hmul
  exact prim.ne_one prime.one_lt (sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz))

/-- The restriction and squared-axis-trace dichotomy in Lemma 3.1 on the presented
satellite group. No hypothesis is made about how the representation was constructed. -/
theorem trace_dichotomy {k : Type*} [Field k] [IsAlgClosed k] {p : ℕ}
    (prime : p.Prime) (odd : Odd p) (reg : (p : k) ≠ 0) (Φ : SplicedGroup p j w →* SL(2,k)) :
    let ρ := Φ.comp (companion p j w)
    (ρ = 1 ∧ (ρ (r p)).1.trace ^ 2 = 4) ∨
      (ρ (fiber p) = -1 ∧ ∃ ξ : k, IsPrimitiveRoot ξ p ∧
        (ρ (r p)).1.trace ^ 2 = 2 + ξ + ξ⁻¹ ∧ (ρ (r p)).1.trace ^ 2 ≠ 4) := by
  let ρ := Φ.comp (companion p j w)
  by_cases comm : Commute (ρ (b p)) (ρ (r p))
  · have ht : ρ = 1 := trivial_companion_of_longitude odd Φ (longitude_eq_one_of_commute odd ρ comm)
    left
    refine ⟨ht, ?_⟩
    change (ρ (r p)).1.trace ^ 2 = 4
    rw [ht]
    simp; norm_num
  · obtain ⟨ξ, hξ, he⟩ := active_trace_spectrum prime reg ρ comm
    right
    exact ⟨(noncommuting_fiber ρ comm).1, ξ, hξ, he, he ▸ active_trace_ne_four prime hξ⟩

end Satellite.Crossing

end

section

open Matrix
open scoped MatrixGroups

namespace Satellite.Crossing

open TorusKnot Splice

variable {k : Type*} [Field k] {p : ℕ}

/-- A common eigenline of a two-dimensional representation, specified by a nonzero vector. -/
def HasInvariantLine {G : Type*} [Group G] (φ : G →* SL(2,k)) : Prop :=
  ∃ v : Fin 2 → k, v ≠ 0 ∧ ∀ g, ∃ c : k, (φ g).1.mulVec v = c • v

private theorem basis_first_column (v : Fin 2 → k) (hv : v ≠ 0) :
    ∃ P : SL(2,k), ∀ i, P.1 i 0 = v i := by
  by_cases h : v 0 = 0
  · have h' : v 1 ≠ 0 := by
      intro e
      apply hv
      ext i
      fin_cases i <;> simp [h,e]
    refine ⟨⟨!![v 0,-(v 1)⁻¹;v 1,0], by simp [Matrix.det_fin_two_of, h']⟩, ?_⟩
    intro i; fin_cases i <;> rfl
  · refine ⟨⟨!![v 0,0;v 1,(v 0)⁻¹], by simp [Matrix.det_fin_two_of, h]⟩, ?_⟩
    intro i; fin_cases i <;> rfl

private theorem conjugate_upper (A P : SL(2,k)) {v : Fin 2 → k} (hp : ∀ i, P.1 i 0 = v i)
    {c : k} (hc : A.1.mulVec v = c • v) : (P⁻¹ * A * P).1 1 0 = 0 := by
  have col (i : Fin 2) : (A.1 * P.1) i 0 = c * P.1 i 0 := by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hp] using congrFun hc i
  have hx : ((P⁻¹).1 * P.1) 1 0 = 0 := by
    rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel]
    rfl
  rw [mul_assoc, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, col, col]
  rw [Matrix.mul_apply, Fin.sum_univ_two] at hx
  linear_combination c * hx

/-- Every reducible restriction to the companion of a representation of the spliced group
is trivial. This is basis-independent and valid in all characteristics for odd `p`. -/
theorem invariant_line_companion_trivial (odd : Odd p) (Φ : SplicedGroup p j w →* SL(2,k))
    (line : HasInvariantLine (Φ.comp (companion p j w))) : Φ.comp (companion p j w) = 1 := by
  obtain ⟨v, hv, eig⟩ := line
  obtain ⟨P, hp⟩ := basis_first_column v hv
  let ψ := ((MulAut.conj P⁻¹).toMonoidHom).comp Φ
  have hupper (g : GroupOf p) : (ψ (companion p j w g)).1 1 0 = 0 := by
    obtain ⟨c, hc⟩ := eig g
    simpa [ψ, MulAut.conj_apply] using conjugate_upper (Φ (companion p j w g)) P hp hc
  have eq := triangular_companion_trivial odd ψ hupper
  apply MonoidHom.ext
  intro g
  apply (MulAut.conj P⁻¹).injective
  simpa [ψ, MonoidHom.comp_apply] using DFunLike.congr_fun eq g

/-- Every nontrivial companion restriction is absolutely irreducible over an algebraically
closed field, has regular fiber minus the identity and has active cyclotomic squared trace. -/
theorem companion_classification [IsAlgClosed k] (prime : p.Prime) (odd : Odd p)
    (reg : (p : k) ≠ 0) (Φ : SplicedGroup p j w →* SL(2,k)) :
    let ρ := Φ.comp (companion p j w)
    (ρ = 1 ∧ (ρ (r p)).1.trace ^ 2 = 4) ∨
      (¬ HasInvariantLine ρ) ∧ ρ (fiber p) = -1 ∧
        ∃ ξ : k, IsPrimitiveRoot ξ p ∧ (ρ (r p)).1.trace ^ 2 = 2 + ξ + ξ⁻¹ ∧
        (ρ (r p)).1.trace ^ 2 ≠ 4 := by
  obtain ht | ⟨hf, ξ, hξ, hs, hd⟩ := trace_dichotomy prime odd reg Φ
  · exact Or.inl ht
  · right
    refine ⟨?_, hf, ξ, hξ, hs, hd⟩
    intro line
    apply hd
    rw [invariant_line_companion_trivial odd Φ line]
    simp; norm_num

end Satellite.Crossing

end

section

open Matrix
open scoped MatrixGroups

namespace Satellite.Companion

private theorem gap_of_trace {k : Type*} [Field k] {q : k} (hq : q ≠ 0)
    (h : (q+q⁻¹)^2 ≠ 4) : q-q⁻¹ ≠ 0 := by
  intro e
  have he := sub_eq_zero.mp e
  have hi := mul_inv_cancel₀ hq
  rw [← he] at hi h
  exact h (by linear_combination 4*hi)

private theorem trace_conj {k : Type*} [Field k] (G A : SL(2,k)) :
    (G*A*G⁻¹).1.trace = A.1.trace := by
  have invG : (G⁻¹).1*G.1=1 := congrArg Subtype.val (inv_mul_cancel G)
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, trace_mul_cycle, invG, one_mul]

/-- A commuting peripheral pair admits one special-linear change of basis which
diagonalizes both members as soon as the meridian has distinct eigenvalues. -/
theorem simultaneous_peripheral {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (M L : SL(2,K)) (hc : Commute M L) (hM : M.1.trace^2 ≠ 4) :
    ∃ (q l : K) (hq : q ≠ 0) (hl : l ≠ 0) (G : SL(2,K)), q-q⁻¹ ≠ 0 ∧
      G*M*G⁻¹ = axis q hq ∧ G*L*G⁻¹ = axis l hl ∧ (L.1.trace^2 ≠ 4 → l-l⁻¹ ≠ 0) := by
  let t := M.1.trace
  obtain ⟨D,hD⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (by decide : 0<2)
  let q := (t+D)/2
  let v := (t-D)/2
  have hv : q*v=1 := by dsimp [q,v]; linear_combination -hD/4
  have hq : q ≠ 0 := left_ne_zero_of_mul_eq_one hv
  have he : v=q⁻¹ := by field_simp; linear_combination hv
  have hsum : t = q+q⁻¹ := by rw [← he]; dsimp [q,v]; ring
  have hgap := gap_of_trace hq (hsum ▸ hM)
  obtain ⟨G,hG⟩ := SatelliteConjugacy.conjugate_of_trace M (axis q hq)
    (by simpa only [axis,trace_fin_two_of] using hsum) hM
  let B := G*L*G⁻¹
  have c : Commute (axis q hq) B := hG ▸ hc.map (MulAut.conj G).toMonoidHom
  have cm : !![q,0;0,q⁻¹]*B.1 = B.1*!![q,0;0,q⁻¹] := congrArg Subtype.val c.eq
  have off1 := congrArg (fun (A : Matrix (Fin 2) (Fin 2) K) => A 0 1) cm
  have off2 := congrArg (fun (A : Matrix (Fin 2) (Fin 2) K) => A 1 0) cm
  simp [mul_apply,Fin.sum_univ_two] at off1 off2
  have h01 : B.1 0 1 = 0 := by
    apply (mul_eq_zero.mp (show (q-q⁻¹)*B.1 0 1=0 by linear_combination off1)).resolve_left hgap
  have h10 : B.1 1 0 = 0 := by
    apply (mul_eq_zero.mp (show (q-q⁻¹)*B.1 1 0=0 by linear_combination -off2)).resolve_left hgap
  have detB := B.2
  rw [det_fin_two,h01,h10] at detB
  simp only [mul_zero,sub_zero] at detB
  let l := B.1 0 0
  have hl : l ≠ 0 := left_ne_zero_of_mul_eq_one detB
  have h11 : B.1 1 1 = l⁻¹ := by field_simp; linear_combination detB
  have hB : B = axis l hl := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axis,h01,h10,h11,l]
  refine ⟨q,l,hq,hl,G,hgap,hG,hB,?_⟩
  intro hL
  apply gap_of_trace hl
  have trL := trace_conj G L
  change B.1.trace = L.1.trace at trL
  rw [hB] at trL
  rw [← trL] at hL
  simpa only [axis,trace_fin_two_of] using hL

end Satellite.Companion

end

section

open Matrix
open scoped MatrixGroups
namespace Satellite.Traces

variable {K : Type*} [CommRing K]

omit [CommRing K] in
private theorem entries (A : Matrix (Fin 2) (Fin 2) K) :
    A = !![A 0 0, A 0 1; A 1 0, A 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem trace_inv (A : SL(2,K)) : A⁻¹.1.trace = A.1.trace := by
  rw [SpecialLinearGroup.coe_inv, entries A.1, adjugate_fin_two_of, trace_fin_two_of,
    trace_fin_two_of, add_comm]

theorem trace_conj (G A : SL(2,K)) : (G*A*G⁻¹).1.trace = A.1.trace := by
  have invG : (G⁻¹).1*G.1=1 := congrArg Subtype.val (inv_mul_cancel G)
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,trace_mul_cycle,invG,one_mul]

/-- The Fricke commutator identity, valid without any field or characteristic hypothesis. -/
theorem fricke (A B : SL(2,K)) :
    (A⁻¹*B⁻¹*A*B).1.trace = A.1.trace^2 + B.1.trace^2 + (A*B).1.trace^2 -
      A.1.trace*B.1.trace*(A*B).1.trace - 2 := by
  have hA := A.2
  have hB := B.2
  rw [det_fin_two] at hA hB
  simp only [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_inv]
  rw [entries A.1,entries B.1]
  simp only [adjugate_fin_two_of,mul_fin_two,trace_fin_two_of]
  linear_combination
    ((B.1 0 0 + B.1 1 1)^2 - 2)*hA +
    ((A.1 0 0)^2 + 2*A.1 0 1*A.1 1 0 + (A.1 1 1)^2)*hB

end Satellite.Traces

end

section

open Matrix
open scoped MatrixGroups
namespace Satellite.Crossing
variable {G : Type*} [Group G]

/-- The return conjugator from the second cap, divided by the one from the first cap.
It is the reversed-twist longitude word in the signed double-twist filling. -/
def outerWord (U V J : G) :=
  (middleTwist U V)⁻¹ * J⁻¹ * middleTwist U V * J

theorem outer_commutes (U V J : G) (first : J*U*J⁻¹=V)
    (annulus : Commute J (twistWord U V)) : Commute (outerWord U V J) U := by
  have cap := (two_caps U V J first).mp annulus
  have eqc : J * second U V * J⁻¹ = (third U V)⁻¹ := eq_inv_of_mul_eq_one_left cap
  let H := middleTwist U V
  change J*(H*U⁻¹*H⁻¹)*J⁻¹ = (H*V*H⁻¹)⁻¹ at eqc
  have eqcap := congrArg Inv.inv eqc
  simp only [_root_.mul_inv_rev, inv_inv] at eqcap
  change H⁻¹*J⁻¹*H*J*U=U*(H⁻¹*J⁻¹*H*J)
  have all : J*(H*U*H⁻¹)*J⁻¹=H*V*H⁻¹ := by
    simpa only [mul_assoc] using eqcap
  calc
    _ = H⁻¹*J⁻¹*H*(J*U*J⁻¹)*J := by group
    _ = H⁻¹*J⁻¹*(H*V*H⁻¹)*H*J := by rw [first]; group
    _ = U*(H⁻¹*J⁻¹*H*J) := by rw [← all]; group

def reversedTwist (U V : G) := (U*V⁻¹)^2*(U⁻¹*V)^2

theorem return_is_reversed (U V : G) (n : ℤ) :
    outerWord U V ((twistWord U V)^n)=(reversedTwist U V)^n*(twistWord U V)^n := by
  let H := middleTwist U V
  let W := twistWord U V
  have base : reversedTwist U V = H⁻¹*W⁻¹*H := by
    simp only [reversedTwist, H, W, middleTwist, twistWord, pow_two, _root_.mul_inv_rev, inv_inv]
    group
  rw [base]
  dsimp only [outerWord]
  change H⁻¹ * (W ^ n)⁻¹ * H * W ^ n = (H⁻¹ * W⁻¹ * H) ^ n * W ^ n
  have hconj := map_zpow (MulAut.conj H⁻¹) W⁻¹ n
  simp only [MulAut.conj_apply, inv_inv] at hconj
  rw [← hconj, inv_zpow', zpow_neg]

variable {K : Type*} [Field K]

lemma trace_squared (A : SL(2,K)) :
    (A^2).1 = A.1.trace • A.1 - 1 := by
  have hd := A.prop
  rw [det_fin_two] at hd
  rw [SpecialLinearGroup.coe_pow, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination -hd | ring

lemma trace_inv (A : SL(2,K)) : A⁻¹.1.trace = A.1.trace := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two_of, trace_fin_two]
  ring

lemma trace_cyclic (A B : SL(2,K)) : (A*B).1.trace=(B*A).1.trace := trace_mul_comm _ _

lemma trace_conj (A B : SL(2,K)) : (A*B*A⁻¹).1.trace = B.1.trace := by
  rw [trace_cyclic, inv_mul_cancel_left]

lemma six_of_unit_trace (A : SL(2,K)) (ht : A.1.trace=1) : A^6 = 1 := by
  have hs := trace_squared A
  rw [ht, one_smul] at hs
  have cube : A^3 = -1 := by
    apply Subtype.ext
    rw [pow_succ, SpecialLinearGroup.coe_mul, hs, sub_mul, one_mul]
    have sq : A.1*A.1=A.1-1 := by simpa [SpecialLinearGroup.coe_pow, pow_two] using hs
    rw [sq]
    simp
  rw [show 6=3*2 from rfl, pow_mul, cube, neg_one_sq]

lemma minus_ten_power (A : SL(2,K)) (ht : A.1.trace=1) : (A^10)⁻¹ = A^2 := by
  have h12 : A^12 = 1 := by rw [show 12=6*2 from rfl, pow_mul, six_of_unit_trace A ht, one_pow]
  exact (eq_inv_of_mul_eq_one_left (a := A^2) (b := A^10)
    (by rw [← pow_add]; exact h12)).symm

/-- The three readings needed in the longitude Fricke polynomial at the explicit point. -/
theorem outer_trace_coordinates (U V : SL(2,K)) (hUV : (U*V⁻¹).1.trace=1)
    (hW : (twistWord U V).1.trace=1) :
    let H := middleTwist U V
    let J := ((twistWord U V)^10)⁻¹
    H.1.trace= -1 ∧ J.1.trace= -1 ∧ (H*J).1.trace=0 := by
  let D := U⁻¹*V
  let W := twistWord U V
  let H := middleTwist U V
  have htD : D.1.trace=1 := by
    calc
      _ = (V⁻¹*U).1.trace := by rw [← trace_inv D]; simp [D]
      _ = (U*V⁻¹).1.trace := trace_cyclic _ _
      _ = 1 := hUV
  have tr₂ (A : SL(2,K)) (hA : A.1.trace=1) : (A^2).1.trace= -1 := by
    rw [trace_squared, hA, one_smul, trace_sub, hA, trace_one, Fintype.card_fin]
    norm_num
  have hH : H.1.trace = -1 := tr₂ D htD
  have hJ : (W ^ 10)⁻¹ = W^2 := minus_ten_power W hW
  have hWH : W*H=U*H*U⁻¹ := by
    change twistWord U V * H=_
    rw [← enclosed_product]
    change U*(H*U⁻¹*H⁻¹)*H=_
    group
  have sq := trace_squared W
  rw [show W.1.trace=1 from hW, one_smul] at sq
  refine ⟨hH, hJ ▸ tr₂ W hW, ?_⟩
  change (H*(W^10)⁻¹).1.trace=0
  rw [hJ, trace_cyclic, SpecialLinearGroup.coe_mul, sq, sub_mul, one_mul, trace_sub]
  change (W*H).1.trace - H.1.trace = 0
  rw [hWH, trace_conj, sub_self]

lemma outer_neg (U V J : SL(2,K)) :
    outerWord U V (-J)=outerWord U V J := by simp [outerWord]

theorem outer_trace_zero (U V : SL(2,K)) (hUV : (U*V⁻¹).1.trace=1)
    (hW : (twistWord U V).1.trace=1) :
    (outerWord U V (-(twistWord U V ^ 10)⁻¹)).1.trace=0 := by
  obtain ⟨a,b,c⟩ := outer_trace_coordinates U V hUV hW
  rw [outer_neg]
  unfold outerWord
  rw [Satellite.Traces.fricke, a, b, c]
  ring

end Satellite.Crossing

end

section

open Matrix
open scoped MatrixGroups
namespace Satellite.Crossing

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem cap_of_rep {G : Type*} [Group G] {n : ℤ}
    (ρ : DoubleTwist.GroupOf n →* G) :
    let U := ρ (PresentedGroup.of .u)
    let V := ρ (PresentedGroup.of .v)
    (twistWord U V)^n * U * ((twistWord U V)^n)⁻¹=V := by
  let A := FreeGroup.of DoubleTwist.Generator.u
  let B := FreeGroup.of DoubleTwist.Generator.v
  let word := twistWord A B
  have hrel : (PresentedGroup.mk _ (word^n*A*(word^n)⁻¹) : DoubleTwist.GroupOf n) =
      PresentedGroup.mk _ B := by
    apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
    exact Set.mem_singleton _
  have hh := congrArg ρ hrel
  simpa only [word, map_twist, map_mul, map_inv, map_zpow, A, B, PresentedGroup.of] using hh

abbrev SatelliteGroup (p : ℕ) := Splice.SplicedGroup p j w
def satelliteU (p : ℕ) : SatelliteGroup p := Splice.pattern p j w u
def satelliteV (p : ℕ) : SatelliteGroup p := Splice.pattern p j w v

/-- A point of the signed double-twist character curve extends through the crossing-circle
splice, with both peripheral matrices identified exactly. Here n = −2p. -/
theorem satellite_of_curve [CharZero K] {p m : ℕ} (hm : 0<m) (hp : p=2*m+1)
    {z c t s L : K} (hz : IsPrimitiveRoot z (2*p))
    (hs : s=DoubleTwist.sTrace c t)
    (hL : (DoubleTwist.signed s (-(2*p : ℕ) : ℤ)).1 * L * (s-2) =
      (DoubleTwist.signed s (-(2*p : ℕ) : ℤ)).1 + (DoubleTwist.signed s (-(2*p : ℕ) : ℤ)).2)
    (hquad : L*t*(t-2)=t-1) (hirr : (t-2)*(t+2-c^2) ≠ 0)
    (hreg : s^2 ≠ 4) (hgood : s^2 ≠ -((z^m)⁻¹-z^m)^2) :
    ∃ Ψ : SatelliteGroup p →* SL(2,K),
      let U := Ψ (satelliteU p)
      let V := Ψ (satelliteV p)
      let W := twistWord U V
      U.1.trace=c ∧ V.1.trace=c ∧ (U*V⁻¹).1.trace=t ∧ W.1.trace=s ∧
      (U.1*V.1 - V.1*U.1).det ≠ 0 ∧
      Ψ (Splice.companion p j w (TorusKnot.meridian p))=W ∧
      Ψ (Splice.companion p j w (TorusKnot.longitude p))=-(W^(2*p))⁻¹ ∧
      (Ψ (Splice.companion p j w (TorusKnot.r p))).1.trace=z+z⁻¹ ∧
      Ψ (Splice.companion p j w (TorusKnot.fiber p))=-1 := by
  obtain ⟨ρ,hρ⟩ := DoubleTwist.representation_of_curve hs hL hquad hirr
  let U := ρ (PresentedGroup.of .u)
  let V := ρ (PresentedGroup.of .v)
  let W := twistWord U V
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hρ
  change W.1.trace = s at h₄
  have cap : (W^(2*p))⁻¹*U*((W^(2*p))⁻¹)⁻¹=V := by
    simpa only [zpow_neg, zpow_natCast, W, U, V] using cap_of_rep ρ
  let F := filledLift p U V cap
  have fw : F (Splice.fill p j w w) = W := filled_w ..
  obtain ⟨Ψ,_,hM,hC,hr,hf,hkeep⟩ := Splice.signed_filling_extends hm hp j w sign sign_j sign_w
    F hz (by simpa only [fw,h₄] using hreg) (by simpa only [fw,h₄] using hgood)
  have atU : Ψ (satelliteU p) = U := (hkeep u sign_u).trans (filled_u ..)
  have atV : Ψ (satelliteV p) = V := (hkeep v sign_v).trans (filled_v ..)
  refine ⟨Ψ, ?_⟩
  dsimp only
  rw [atU,atV]
  exact ⟨h₁,h₂,h₃,h₄,h₅,hM.trans fw,by simpa only [fw] using hC,hr,hf⟩

/-- A concrete characteristic-zero representation of the p=5 splice in the n=−10
convention. Both original meridians survive with noncommuting images. -/
theorem five_splice [CharZero K] {z : K} (hz : IsPrimitiveRoot z 10) :
    ∃ (c : K) (Ψ : SatelliteGroup 5 →* SL(2,K)),
      let U := Ψ (satelliteU 5)
      let V := Ψ (satelliteV 5)
      let W := twistWord U V
      c^2=2 ∧ U.1.trace=c ∧ V.1.trace=c ∧ (U*V⁻¹).1.trace=1 ∧ W.1.trace=1 ∧
      (U.1*V.1 - V.1*U.1).det ≠ 0 ∧
      Ψ (Splice.pattern 5 j w j) = -((W^10)⁻¹) ∧
      Ψ (Splice.companion 5 j w (TorusKnot.meridian 5))=W ∧
      Ψ (Splice.companion 5 j w (TorusKnot.longitude 5))=-(W^10)⁻¹ ∧
      (Ψ (Splice.companion 5 j w (TorusKnot.r 5))).1.trace=z+z⁻¹ ∧
      Ψ (Splice.companion 5 j w (TorusKnot.fiber 5))=-1 := by
  obtain ⟨c,ρ,hρ⟩ := DoubleTwist.minus_ten_witness (K := K)
  let U := ρ (PresentedGroup.of .u)
  let V := ρ (PresentedGroup.of .v)
  let W := twistWord U V
  obtain ⟨hc,h₁,h₂,h₃,h₄,h₅⟩ := hρ
  change W.1.trace = 1 at h₄
  have cap : (W^(2*5))⁻¹*U*((W^(2*5))⁻¹)⁻¹=V := by
    change (twistWord U V ^ (-(10 : ℤ))) * U * (twistWord U V ^ (-(10 : ℤ)))⁻¹ = V
    exact cap_of_rep ρ
  let F := filledLift 5 U V cap
  have fw : F (Splice.fill 5 j w w) = W := filled_w ..
  obtain ⟨Ψ,hall,hM,hC,hr,hf,hkeep⟩ := Splice.signed_filling_extends (m := 2) (by decide)
    (p := 5) (by decide) j w sign sign_j sign_w F hz (by rw [fw,h₄]; norm_num)
    (by rw [fw,h₄]; exact DoubleTwist.trace_one_avoids_exception hz)
  have atU : Ψ (satelliteU 5) = U := (hkeep u sign_u).trans (filled_u ..)
  have atV : Ψ (satelliteV 5) = V := (hkeep v sign_v).trans (filled_v ..)
  refine ⟨c,Ψ, ?_⟩
  dsimp only
  rw [atU,atV]
  refine ⟨hc,h₁,h₂,h₃,h₄,h₅,?_,hM.trans fw,by simpa only [fw] using hC,hr,hf⟩
  rw [hall,sign_j,Splice.scalarSign_neg,Splice.fill_seam, map_inv, map_pow, fw, neg_one_mul]

end Satellite.Crossing

end

section

open Matrix
open scoped MatrixGroups
namespace Satellite.Crossing

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

def satelliteLongitude (p : ℕ) : SatelliteGroup p :=
  outerWord (satelliteU p) (satelliteV p) (Splice.pattern p j w j)

lemma map_outer {A B : Type*} [Group A] [Group B] (φ : A →* B) (a b s : A) :
    φ (outerWord a b s)=outerWord (φ a) (φ b) (φ s) := by simp [outerWord,middleTwist]

/-- The periodic trace-one points give representations of the spliced presentations for
all admissible primes in the progression. The outer longitude has trace zero. -/
theorem prime_satellite_pin {p : ℕ} (prime : p.Prime) (large : 5≤p) (residue : p%3=2)
    {z : K} (hz : IsPrimitiveRoot z (2*p)) :
    ∃ (c : K) (Ψ : SatelliteGroup p →* SL(2,K)),
      let U := Ψ (satelliteU p)
      let V := Ψ (satelliteV p)
      let W := twistWord U V
      c^2=2 ∧ U.1.trace=c ∧ V.1.trace=c ∧ (U*V⁻¹).1.trace=1 ∧ W.1.trace=1 ∧
      (U.1*V.1 - V.1*U.1).det ≠ 0 ∧ (Ψ (satelliteLongitude p)).1.trace=0 ∧
      Ψ (Splice.pattern p j w j) = -((W^(2*p))⁻¹) ∧
      Ψ (Splice.companion p j w (TorusKnot.meridian p))=W ∧
      Ψ (Splice.companion p j w (TorusKnot.longitude p))=-(W^(2*p))⁻¹ ∧
      (Ψ (Splice.companion p j w (TorusKnot.r p))).1.trace=z+z⁻¹ ∧
      Ψ (Splice.companion p j w (TorusKnot.fiber p))=-1 := by
  obtain ⟨m,hm⟩ := prime.odd_of_ne_two (by omega)
  have half : p=2*m+1 := by omega
  let n := -((2*p : ℕ) : ℤ)
  have hn := DoubleTwist.filling_period p residue
  obtain ⟨c,U,V,ρ,hu,hv,hc,h₁,h₂,h₃,h₄,h₅⟩ := DoubleTwist.periodic_witness (K := K) _ hn
  let W := twistWord U V
  change W.1.trace=1 at h₄
  have cap : (W^(2*p))⁻¹*U*((W^(2*p))⁻¹)⁻¹=V := by
    have a := cap_of_rep ρ
    simpa only [hu,hv,zpow_neg,zpow_natCast,W] using a
  let F := filledLift p U V cap
  have fw : F (Splice.fill p j w w) = W := filled_w ..
  obtain ⟨Ψ,hall,hM,hC,hr,hf,hkeep⟩ := Splice.signed_filling_extends
    (show 0<m by omega) half j w sign sign_j sign_w F hz (by rw [fw,h₄]; norm_num)
      (by rw [fw,h₄]; exact DoubleTwist.trace_one_avoids_all_prime_companions prime large half hz)
  have atU : Ψ (satelliteU p)=U := (hkeep u sign_u).trans (filled_u ..)
  have atV : Ψ (satelliteV p)=V := (hkeep v sign_v).trans (filled_v ..)
  have atj : Ψ (Splice.pattern p j w j) = -((W^(2*p))⁻¹) := by
    rw [hall,sign_j,Splice.scalarSign_neg,Splice.fill_seam, map_inv, map_pow, fw, neg_one_mul]
  have period : (W^(2*p))⁻¹=(W^10)⁻¹ := by
    have h6 : W^(6:ℤ)=1 := by exact_mod_cast six_of_unit_trace W h₄
    have h : W^(-((2*p:ℕ):ℤ))=W^(-10:ℤ) := by
      rw [hn,zpow_add,zpow_mul,h6]; simp
    change W^(-((2*p:ℕ):ℤ))=W^(-((10:ℕ):ℤ)) at h
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at h
    exact h
  refine ⟨c,Ψ, ?_⟩
  dsimp only
  rw [atU,atV]
  refine ⟨hc,h₁,h₂,h₃,h₄,h₅,?_,atj,hM.trans fw,by simpa only [fw] using hC,hr,hf⟩
  rw [satelliteLongitude,map_outer,atU,atV,atj,period]
  exact outer_trace_zero U V h₃ h₄

end Satellite.Crossing

end

section

open Matrix
open scoped MatrixGroups
namespace Satellite.Crossing

/-- The outside meridian and return longitude commute already in the spliced group. -/
theorem satellite_peripheral_commutes (p : ℕ) :
    Commute (satelliteU p) (satelliteLongitude p) := by
  let U := FreeGroup.of Gen.u
  let V := FreeGroup.of Gen.v
  let J := FreeGroup.of Gen.j
  let W := twistWord U V
  have cap : j*u*j⁻¹=v := by
    apply mul_inv_eq_one.mp
    have h := PresentedGroup.one_of_mem (rels := rels) (x := J*U*J⁻¹*V⁻¹)
      (by exact Set.mem_insert _ _)
    simpa only [map_mul,map_inv,j,u,v,PresentedGroup.of,U,V,J] using h
  have ann : Commute j w := by
    apply mul_inv_eq_iff_eq_mul.mp
    apply mul_inv_eq_one.mp
    have h := PresentedGroup.one_of_mem (rels := rels) (x := J*W*J⁻¹*W⁻¹)
      (by exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    simpa only [map_mul,map_inv,map_twist,j,w,u,v,PresentedGroup.of,U,V,J,W] using h
  have hc := ((outer_commutes u v j cap ann).symm.map (Splice.pattern p j w))
  simpa only [map_outer,satelliteU,satelliteV,satelliteLongitude] using hc

/-- At the trace-one splice points, the regular meridian and longitude diagonalize
in one basis, and the squared ratio of eigenvalue gaps is exactly two. -/
theorem prime_peripheral_eigenvalues {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {p : ℕ} (prime : p.Prime) (large : 5≤p) (residue : p%3=2)
    {z : K} (hz : IsPrimitiveRoot z (2*p)) :
    ∃ (Ψ : SatelliteGroup p →* SL(2,K)) (q l : K) (hq : q ≠ 0) (hl : l ≠ 0) (G : SL(2,K)),
      q-q⁻¹ ≠ 0 ∧ l-l⁻¹ ≠ 0 ∧
      G*(Ψ (satelliteU p))*G⁻¹ = Companion.axis q hq ∧
      G*(Ψ (satelliteLongitude p))*G⁻¹ = Companion.axis l hl ∧
      ((l-l⁻¹)/(q-q⁻¹))^2 = 2 ∧
      (Ψ (Splice.companion p j w (TorusKnot.r p))).1.trace=z+z⁻¹ := by
  obtain ⟨c,Ψ,hc,hm,_,_,_,_,hlong,_,_,_,hr,_⟩ := prime_satellite_pin prime large residue hz
  let M := Ψ (satelliteU p)
  let L := Ψ (satelliteLongitude p)
  have mreg : M.1.trace^2 ≠ 4 := by
    change (Ψ (satelliteU p)).1.trace^2 ≠ 4
    rw [hm,hc]
    norm_num
  have lreg : L.1.trace^2 ≠ 4 := by
    change (Ψ (satelliteLongitude p)).1.trace^2 ≠ 4
    rw [hlong]
    norm_num
  obtain ⟨q,l,hq,hl,G,dq,dm,dl,gap⟩ := Companion.simultaneous_peripheral M L
    ((satellite_peripheral_commutes p).map Ψ) mreg
  have tq := trace_conj G M
  have tl := trace_conj G L
  rw [dm] at tq
  rw [dl] at tl
  simp only [Companion.axis, trace_fin_two_of] at tq tl
  change q+q⁻¹=(Ψ (satelliteU p)).1.trace at tq
  change l+l⁻¹=(Ψ (satelliteLongitude p)).1.trace at tl
  rw [hm] at tq
  rw [hlong] at tl
  have diffsq (a : K) (ha : a≠0) : (a-a⁻¹)^2 = (a+a⁻¹)^2-4 := by
    field_simp
    ring
  refine ⟨Ψ,q,l,hq,hl,G,dq,gap lreg,dm,dl,?_,hr⟩
  rw [div_pow,diffsq _ hl,diffsq _ hq,tq,tl,hc]
  norm_num

end Satellite.Crossing

end
