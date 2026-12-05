import Mathlib.Algebra.Polynomial.Basis
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TwoSurfaceTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Bounding cylinders and paired torus characters

The two parallel torus inclusions in the product cap induce the same maps on
ordinary singular homology. At a matched free-handle representation, closing
the defining transport and its dual gives the normalized squared trace.
Tensoring parallel copies gives a linearly independent family of values.

The final comparison uses a nonzero specialized vacuum and compatibility of
the insertion operator with the closed comparison. Establishing these properties
for the actual Khovanov sewing is a separate geometric input.

References: OpenAI, *Exotic four-spheres detected by Khovanov homology*,
equation (4.2), Theorem 10.6, and the proof of Theorem 1.2 in Section 13.
-/

/- Parallel torus fibers in the cap -/
section
open scoped unitInterval
open Topology CategoryTheory AlgebraicTopology HomologicalComplex

universe w v u
namespace PolygonCap

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- A copy of the whole first factor at a point of the second factor. -/
def sliceAt (X : Type w) [TopologicalSpace X] (p : Y) : C(X, X × Y) :=
  ⟨fun x => (x,p), continuous_id.prodMk continuous_const⟩

/-- Taking a product with a path fills the two endpoint slices by a cylinder. -/
def cylinderMap (X : Type w) [TopologicalSpace X] {p q : Y} (γ : Path p q) :
    C(X × I, X × Y) :=
  ⟨Prod.map id γ, continuous_fst.prodMk (γ.continuous.comp continuous_snd)⟩

theorem cylinder_ends {p q : Y} (γ : Path p q) (x : X) :
    cylinderMap X γ (x,0) = (x,p) ∧ cylinderMap X γ (x,1) = (x,q) := by
  simp [cylinderMap]

theorem cylinder_embedding {p q : Y} (γ : Path p q) (h : IsEmbedding γ) :
    IsEmbedding (cylinderMap X γ) := IsEmbedding.id.prodMap h

theorem cylinder_range {p q : Y} (γ : Path p q) :
    Set.range (cylinderMap X γ) = (Set.univ : Set X) ×ˢ Set.range γ := by
  change Set.range (Prod.map id γ) = _
  rw [Set.range_prodMap, Set.range_id]

def pathSliceHomotopy (X : Type w) [TopologicalSpace X] {p q : Y} (γ : Path p q) :
    (sliceAt X p).Homotopy (sliceAt X q) where
  toFun u := (u.2, γ u.1)
  continuous_toFun := continuous_snd.prodMk (γ.continuous.comp continuous_fst)
  map_zero_left x := by simp [sliceAt]
  map_one_left x := by simp [sliceAt]

/-- In every degree the two endpoint slices act identically on singular homology.
Thus their oppositely signed images of any given homology class cancel. -/
theorem slice_homology_eq (X : Type w) [TopologicalSpace X] {p q : Y} (γ : Path p q)
    {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasCoproducts.{w} C]
    [CategoryWithHomology C] (R : C) (n : ℕ) :
    homologyMap (((singularChainComplexFunctor C).obj R).map (TopCat.ofHom (sliceAt X p))) n =
    homologyMap (((singularChainComplexFunctor C).obj R).map (TopCat.ofHom (sliceAt X q))) n :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (pathSliceHomotopy X γ) R n

/-- The line segment between distinct points in a convex planar region is an embedded arc. -/
theorem arc_in_convex {S : Set ℂ} (hS : Convex ℝ S) (p q : S) (hpq : p ≠ q) :
    ∃ γ : Path p q, IsEmbedding γ := by
  let seg := Path.segment p.val q.val
  have hmem (s : I) : seg s ∈ S := by
    apply (hS.segment_subset p.property q.property)
    exact (Path.range_segment p.val q.val).symm ▸ ⟨s,rfl⟩
  let γ : Path p q := {
    toFun := fun s => ⟨seg s, hmem s⟩
    continuous_toFun := seg.continuous.subtype_mk _
    source' := Subtype.ext seg.source
    target' := Subtype.ext seg.target }
  have hinj : Function.Injective γ := fun i j h =>
    Path.segment_injective_of_ne (Subtype.coe_ne_coe.mpr hpq) (congrArg Subtype.val h)
  exact ⟨γ, (γ.continuous.isClosedEmbedding hinj).isEmbedding⟩

/-- Two distinct parallel torus fibers in the open unit disk are the endpoint slices
of an embedded cylinder. Its image is exactly the product of the torus and the arc. -/
theorem torus_disk_cylinder (p q : Metric.ball (0 : ℂ) 1) (hpq : p ≠ q) :
    ∃ γ : Path p q, IsEmbedding (cylinderMap (Circle × Circle) γ) ∧
      (∀ x : Circle × Circle, cylinderMap _ γ (x,0) = (x,p) ∧ cylinderMap _ γ (x,1) = (x,q)) ∧
      Set.range (cylinderMap (Circle × Circle) γ) = Set.univ ×ˢ Set.range γ := by
  obtain ⟨γ,h⟩ := arc_in_convex (convex_ball _ _) p q hpq
  exact ⟨γ, cylinder_embedding γ h, cylinder_ends γ, cylinder_range γ⟩

end PolygonCap
end

/- Annular closure and the defining and dual characters -/
section
open Matrix
open scoped Kronecker MatrixGroups

namespace PolygonCap

abbrev Plane (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev PairIndex := Fin 2 × Fin 2

variable {K : Type*} [Field K]

/-- Closing the transport by a cup and a cap contracts its input and output indices. -/
def annularClosure (A : Plane K) : K :=
  ∑ i, ∑ j, (if j = i then (1 : K) else 0) * A i j

lemma closure_eq_trace (A : Plane K) : annularClosure A = trace A := by
  simp [annularClosure, Matrix.trace, Matrix.diag_apply, ite_mul]

/-- Parallel blue cores with opposite orientations carry the defining transport and
its contragredient. The Kronecker product acts on their joint tensor indices. -/
noncomputable def pairedTransport (G : Plane K) : Matrix PairIndex PairIndex K :=
  G ⊗ₖ G⁻¹ᵀ

lemma opposite_closures (G : Plane K) :
    trace (pairedTransport G) = annularClosure G * annularClosure G⁻¹ᵀ := by
  simp [pairedTransport, closure_eq_trace, Matrix.trace_kronecker]

lemma trace_adjugate_two (G : Plane K) : trace (adjugate G) = trace G := by
  rw [adjugate_fin_two, trace_fin_two_of, trace_fin_two, add_comm]

/-- Equation (4.2) with the determinant normalization of the projective character. -/
lemma paired_character (G : Plane K) :
    trace (pairedTransport G) = (trace G) ^ 2 / det G := by
  rw [opposite_closures, closure_eq_trace, closure_eq_trace, trace_transpose,
    Matrix.inv_def, trace_smul, trace_adjugate_two, Ring.inverse_eq_inv]
  change trace G * ((det G)⁻¹ * trace G) = _
  ring

lemma projective_scale (G : Plane K) {a : K} (ha : a ≠ 0) :
    trace (pairedTransport (a • G)) = trace (pairedTransport G) := by
  simp only [paired_character, trace_smul, det_smul, Fintype.card_fin, smul_eq_mul]
  rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

lemma projective_conjugacy (G : Plane K) (S : (Plane K)ˣ) :
    trace (pairedTransport (S.val * G * (S⁻¹).val)) = trace (pairedTransport G) := by
  rw [paired_character, paired_character, trace_units_conj, det_units_conj]

/-- Transport on the tensor product indexed by the parallel opposite pairs. The empty
tensor product has one basis vector indexed by the empty function. -/
noncomputable def parallelTransport (G : Plane K) (j : ℕ) :
    Matrix (Fin j → PairIndex) (Fin j → PairIndex) K :=
  fun a b => ∏ i, pairedTransport G (a i) (b i)

theorem parallel_character (G : Plane K) (j : ℕ) :
    trace (parallelTransport G j) = ((trace G) ^ 2 / det G) ^ j := by
  classical
  change (∑ a : Fin j → PairIndex, ∏ i, pairedTransport G (a i) (a i)) = _
  rw [← Fintype.prod_sum (f := fun (_ : Fin j) (v : PairIndex) => pairedTransport G v v)]
  change (∏ _ : Fin j, trace (pairedTransport G)) = _
  simp [paired_character, div_pow]

lemma empty_character (G : Plane K) : trace (parallelTransport G 0) = 1 := by
  rw [parallel_character, pow_zero]

lemma sl_parallel_character (G : SL(2,K)) (j : ℕ) :
    trace (parallelTransport G.val j) = (trace G.val ^ 2) ^ j := by
  rw [parallel_character, G.property, div_one]

/-- A meridian killed by the filling disk has identity holonomy. Both blue orientations
evaluate to two and the paired cable-leg specialization is four. -/
theorem filled_meridian {Γ : Type*} [Group Γ] (ρ : Γ →* SL(2,K)) {m : Γ} (hm : m = 1) :
    annularClosure (ρ m).val = 2 ∧ annularClosure (ρ m).val⁻¹ᵀ = 2 ∧
      trace (pairedTransport (ρ m).val) = 4 := by
  subst m
  simp [closure_eq_trace, paired_character]
  norm_num

end PolygonCap
end

/- Comparison with the adjoint character -/
section
open Matrix
open scoped Matrix

namespace PolygonCap

variable {K : Type*} [Field K]

/-- Coordinates on traceless two-by-two matrices in the ordered basis E₁₂, E₂₁, diag(1,-1). -/
def tracelessCoordinates (v : Fin 3 → K) : Plane K := !![v 2,v 0;v 1,-v 2]

noncomputable def adjointTransport (G : Plane K) : Matrix (Fin 3) (Fin 3) K :=
  let a := G 0 0
  let b := G 0 1
  let c := G 1 0
  let d := G 1 1
  G.det⁻¹ • !![a^2,-b^2,-2*a*b; -c^2,d^2,2*c*d; -a*c,b*d,a*d+b*c]

/-- This three-dimensional matrix acts by conjugating a traceless matrix. -/
theorem adjoint_is_conjugation (G : Plane K) (v : Fin 3 → K) :
    tracelessCoordinates ((adjointTransport G).mulVec v) =
      G * tracelessCoordinates v * G⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tracelessCoordinates, adjointTransport, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three, smul_eq_mul] <;> ring

/-- The opposite-oriented pair includes the scalar line. Its character equals one plus
the adjoint character, including at the trivial holonomy where the two give 4 and 3. -/
theorem paired_eq_one_add_adjoint (G : Plane K) (hu : G.det ≠ 0) :
    trace (pairedTransport G) = 1 + trace (adjointTransport G) := by
  rw [paired_character, adjointTransport, trace_smul, trace_fin_three_of, smul_eq_mul]
  field_simp
  rw [trace_fin_two, det_fin_two]
  ring

end PolygonCap
end

/- The sign of compatible boundary readings -/
section
open Matrix
open scoped BigOperators

namespace PolygonCap

variable {K E V : Type*} [Field K] [Fintype E] [Fintype V] [DecidableEq V]

/-- In the compatible oriented model of the slot collars, an outgoing sheet carries
the defining transport and an incoming sheet its dual. Loops at one seam contribute both. -/
noncomputable def seamReading (src dst : E → V) (G : E → Plane K) (v : V) : K :=
  (∏ e, if src e = v then annularClosure (G e) else 1) *
  (∏ e, if dst e = v then annularClosure (G e)⁻¹ᵀ else 1)

/-- Grouping the two oriented sheets at every slot computes the numerator of (10.1).
This only uses that the two incident readings come from those compatible transports. -/
theorem seam_product (src dst : E → V) (G : E → Plane K) :
    ∏ v, seamReading src dst G v = ∏ e, trace (pairedTransport (G e)) := by
  classical
  simp only [seamReading, Finset.prod_mul_distrib]
  rw [Finset.prod_comm, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (v : V) (e : E) => if dst e = v then annularClosure (G e)⁻¹ᵀ else 1)]
  simp only [Finset.prod_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun e _ => (opposite_closures (G e)).symm)

theorem compatible_seam_volume (src dst : E → V) (G : E → Plane K)
    (regular : ∀ e, trace (pairedTransport (G e)) ≠ 0) :
    (∏ v, seamReading src dst G v) / (∏ e, trace (pairedTransport (G e))) = 1 := by
  rw [seam_product]
  exact div_self (Finset.prod_ne_zero_iff.mpr (fun e _ => regular e))

end PolygonCap
end

/- Cap characters at a matched handle representation -/
section
open Matrix Polynomial
open scoped MatrixGroups

namespace PolygonCap

/-- The traces of the parallel transport matrices themselves are linearly independent
whenever the one-pair character is transcendental over the coefficient field. -/
theorem independent_parallel_characters {k K : Type*} [Field k] [Field K] [Algebra k K]
    (g : SL(2,K)) (hinj : Function.Injective (aeval (trace g.val ^ 2) : k[X] →ₐ[k] K)) :
    LinearIndependent k (fun j : ℕ => trace (parallelTransport g.val j)) := by
  let f := (aeval (trace g.val ^ 2) : k[X] →ₐ[k] K).toLinearMap
  have hb := (basisMonomials k).linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hinj)
  simpa [Function.comp_def, f, coe_basisMonomials, aeval_monomial, sl_parallel_character] using hb

/-- At a common solution of the two knot-parameter equations and the Fricke equation,
the free handle is represented by actual matrices. The cap characters for its second
generator, which reads polygon zero, are linearly independent over the base field. -/
theorem matched_polygon_cap_characters {k L : Type*} [Field k] [CharZero k] [Field L]
    [CharZero L] [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L]
    [IsAlgClosed L] (q h Q H : k) (hq : q-q⁻¹ ≠ 0) (hh : h ≠ 0)
    (hQ : Q-Q⁻¹ ≠ 0) (hH : H ≠ 0) (U : L) (hU : U ≠ 0) :
    let C := algebraMap k L
    ∃ (x y X Y Z : L) (ρ : FreeGroup (Fin 2) →* SL(2,L)),
      let a := FreeGroup.of (0 : Fin 2)
      let b := FreeGroup.of (1 : Fin 2)
      x-2 = C h*(x^2+y^2+(C (q+q⁻¹))^2-C (q+q⁻¹)*x*y-4) ∧
      y-2 = C H*(X^2+Y^2+(C (Q+Q⁻¹))^2-C (Q+Q⁻¹)*X*Y-4) ∧
      Z^2 = (X^2-4)*(x^2-4)+4*(Y-2) ∧
      trace (ρ a).val = X ∧ trace (ρ b).val = x ∧
      trace (ρ (a*b)).val = (X*x+Z)/2 ∧ trace (ρ (a*b*a⁻¹*b⁻¹)).val = Y ∧
      LinearIndependent k (fun j : ℕ => trace (parallelTransport (ρ b).val j)) := by
  obtain ⟨x,y,X,Y,Z,m1,m2,m3,_,inj⟩ := MatchedTrace.full_match_detects
    q h Q H hq hh hQ hH U hU
  obtain ⟨ρ,ha,hb,hab,hc⟩ := MatchedTrace.handle_bar_representation m3
  refine ⟨x,y,X,Y,Z,ρ,m1,m2,m3,ha,hb,hab,hc,independent_parallel_characters _ ?_⟩
  rwa [show trace (ρ (FreeGroup.of (1 : Fin 2))).val = x from hb]

end PolygonCap
end

/- Balanced tensor placement and comparison -/
section
open Matrix Polynomial
open scoped MatrixGroups TensorProduct

namespace PolygonCap

variable {k L P Q W V : Type*} [Field k] [Field L] [Algebra k L]
    [AddCommGroup P] [Module L P] [AddCommGroup Q] [Module L Q]
    [AddCommGroup W] [Module k W] [Module L W] [IsScalarTower k L W]
    [AddCommGroup V] [Module k V]

/-- After specialization to a matched field, a nonzero vacuum in a balanced tensor
detects every parallel pair placed on the first factor. No value of a nonempty
closed surface is an input to this calculation. -/
theorem relative_cap_survival (g : SL(2,L))
    (ind : Function.Injective (aeval (trace g.val ^ 2) : k[X] →ₐ[k] L))
    (p : P) (q : Q) (realize : P ⊗[L] Q →ₗ[L] W) (survival : realize (p ⊗ₜ q) ≠ 0) :
    LinearIndependent k (fun j : ℕ =>
      realize (((trace (parallelTransport g.val j)) • p) ⊗ₜ q)) := by
  let m := ((LinearMap.id : L →ₗ[L] L).smulRight (realize (p ⊗ₜ q))).restrictScalars k
  have inj : Function.Injective m := smul_left_injective L survival
  have h := (independent_parallel_characters g ind).map' m (LinearMap.ker_eq_bot.mpr inj)
  simpa [Function.comp_def, m, ← TensorProduct.smul_tmul'] using h

/-- At the closed comparison, normalization of the vacuum and naturality for inserting
one pair give all powers at once. The comparison need only be injective on the vacuum's
one-dimensional line over the matched field, expressed by its nonzero image. -/
theorem iterated_closed_placement (g : SL(2,L))
    (ind : Function.Injective (aeval (trace g.val ^ 2) : k[X] →ₐ[k] L))
    (vac : V) (place : Module.End k V) (compare : V →ₗ[k] W)
    (p : P) (q : Q) (realize : P ⊗[L] Q →ₗ[L] W)
    (survival : realize (p ⊗ₜ q) ≠ 0)
    (normalize : compare vac = realize (p ⊗ₜ q))
    (intertwine : ∀ v, compare (place v) = trace (pairedTransport g.val) • compare v) :
    LinearIndependent k (fun j : ℕ => (place ^ j) vac) := by
  have same (j : ℕ) : compare ((place ^ j) vac) =
      realize ((trace (parallelTransport g.val j) • p) ⊗ₜ q) := by
    rw [← TensorProduct.smul_tmul', map_smul, sl_parallel_character]
    induction j with
    | zero => simpa using normalize
    | succ j ih =>
      rw [pow_succ' place, Module.End.mul_apply, intertwine, ih, paired_character, g.property,
        div_one, smul_smul, pow_succ' (_ ^ 2) j]
  apply LinearIndependent.of_comp compare
  simpa only [Function.comp_def, same] using relative_cap_survival g ind p q realize survival

end PolygonCap
end

#print axioms PolygonCap.torus_disk_cylinder
#print axioms PolygonCap.slice_homology_eq
#print axioms PolygonCap.paired_character
#print axioms PolygonCap.paired_eq_one_add_adjoint
#print axioms PolygonCap.compatible_seam_volume
#print axioms PolygonCap.filled_meridian
#print axioms PolygonCap.matched_polygon_cap_characters
#print axioms PolygonCap.relative_cap_survival
#print axioms PolygonCap.iterated_closed_placement

open scoped unitInterval
open Topology

noncomputable section
namespace PolygonCap

private def offset (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹

private theorem offset_pos (n : ℕ) : 0 < offset n := by unfold offset; positivity

private theorem offset_le (n : ℕ) : offset n ≤ 1/2 := by
  unfold offset
  rw [inv_le_comm₀ (by positivity) (by positivity)]
  simp

/-- The segment at real coordinate 1/(n+2) has imaginary coordinates from 0 to 1/4. -/
def diskPoint (n : ℕ) (t : I) : Metric.ball (0 : ℂ) 1 :=
  ⟨(offset n : ℂ) + ((t.val/4 : ℝ) : ℂ)*Complex.I, by
    rw [Metric.mem_ball, dist_zero_right]
    calc
      _ ≤ ‖(offset n : ℂ)‖ + ‖((t.val/4 : ℝ) : ℂ)*Complex.I‖ := norm_add_le _ _
      _ < 1 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (offset_pos n),
          abs_of_nonneg (div_nonneg t.property.1 (by norm_num) : 0 ≤ t.val/4)]
        linarith [offset_le n, t.property.2]⟩

def verticalArc (n : ℕ) : Path (diskPoint n 0) (diskPoint n 1) where
  toFun := diskPoint n
  continuous_toFun := by
    unfold diskPoint
    fun_prop
  source' := rfl
  target' := rfl

theorem verticalArc_embedding (n : ℕ) : IsEmbedding (verticalArc n) := by
  apply (Continuous.isClosedEmbedding (verticalArc n).continuous ?_).isEmbedding
  intro s t h
  have eq := congrArg (fun p : Metric.ball (0 : ℂ) 1 => p.val.im) h
  change (diskPoint n s).val.im = (diskPoint n t).val.im at eq
  simp [diskPoint] at eq
  exact Subtype.ext (by linarith)

private theorem offset_injective : Function.Injective offset := by
  intro m n h
  have e : (m : ℝ) + 2 = n + 2 := inv_injective h
  exact_mod_cast (add_right_cancel e)

theorem verticalArc_disjoint : Pairwise fun m n =>
    Disjoint (Set.range (verticalArc m)) (Set.range (verticalArc n)) := by
  intro m n hm
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨t,e⟩
  have a := congrArg (fun p : Metric.ball (0 : ℂ) 1 => p.val.re) e
  change (diskPoint n t).val.re = (diskPoint m s).val.re at a
  exact hm (offset_injective (by simpa [diskPoint] using a.symm))

/-- Countably many pairs of parallel tori in one open tubular disk bound
simultaneously by embedded cylinders whose images are pairwise disjoint. -/
theorem disjoint_torus_cylinders :
    (∀ n, IsEmbedding (cylinderMap (Circle × Circle) (verticalArc n))) ∧
    (Pairwise fun m n => Disjoint (Set.range (cylinderMap (Circle × Circle) (verticalArc m)))
      (Set.range (cylinderMap (Circle × Circle) (verticalArc n)))) ∧
    (∀ n (x : Circle × Circle),
      cylinderMap _ (verticalArc n) (x,0) = (x,diskPoint n 0) ∧
      cylinderMap _ (verticalArc n) (x,1) = (x,diskPoint n 1)) := by
  refine ⟨fun n => cylinder_embedding _ (verticalArc_embedding n), ?_, fun n => cylinder_ends _⟩
  intro m n hn
  rw [cylinder_range,cylinder_range]
  apply Set.disjoint_left.mpr
  intro x hm hn'
  exact Set.disjoint_left.mp (verticalArc_disjoint hn) hm.2 hn'.2

end PolygonCap

#print axioms PolygonCap.disjoint_torus_cylinders
