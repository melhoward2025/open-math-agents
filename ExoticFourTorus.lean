import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Lifting

/-!
# A conditional Lean proof of the exotic four-torus implication

The target uses the product torus model and exact predicate in Left to Solve
problem mo-133797. All imports are from Mathlib. This file can be checked with
Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.
The main theorem is ExoticTorus.Source.exotic_four_torus_of_coordinate_ball_nonembedding
in the FourTorusConstruction namespace. Its input is a smooth coordinate disk
whose complement is a topological closed ball, with its boundary identified,
whose inclusion is a smooth embedding, and which admits no smooth embedding
in the standard four-sphere. The geometric input comes from Theorem 1.1(3) of OpenAI,
*Exotic four-spheres detected by Khovanov homology* (December 4, 2026).
This file does not formalize the Khovanov calculation.
-/

namespace FourTorusConstruction

/- The four-torus and its smooth product model -/
section
/-!
# Existence of an exotic smooth four-torus

The question asks whether some smooth four-manifold is homeomorphic to the standard
four-torus while admitting no smooth diffeomorphism to it.

[MathOverflow question](https://mathoverflow.net/questions/133797/do-there-exist-exotic-4-tori)
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_133797

abbrev Torus4 := Circle × Circle × Circle × Circle

noncomputable abbrev TorusModel := (𝓡 1).prod ((𝓡 1).prod ((𝓡 1).prod (𝓡 1)))

def ExoticFourTorus : Prop :=
    ∃ (M : Type) (topology : TopologicalSpace M),
      letI : TopologicalSpace M := topology
      ∃ charts : ChartedSpace
          (ModelProd (EuclideanSpace ℝ (Fin 1))
            (ModelProd (EuclideanSpace ℝ (Fin 1))
              (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))) M,
        letI : _ := charts
        IsManifold TorusModel ∞ M ∧
          Nonempty (M ≃ₜ Torus4) ∧
          ¬ Nonempty (Diffeomorph TorusModel TorusModel M Torus4 ∞)

end OMA.S_mo_133797
end

/- Reduction to an obstructed open patch and a covering theorem -/
section
-- Reduction mo-133797.R1 of Do there exist exotic 4-tori?
-- Credit: @melhoward2025

open scoped Manifold ContDiff
open OMA.S_mo_133797

namespace OMA.R_mo_133797_R1

-- The open interior of the punctured Khovanov sphere contains an inward
-- collar copy of the compact ball that cannot embed smoothly in the sphere.
-- Insert this punctured sphere into a coordinate ball in the standard torus.
def H1 : Prop :=
  ∃ (B : Type) (bt : TopologicalSpace B),
    letI : TopologicalSpace B := bt
    ∃ bc : ChartedSpace (EuclideanSpace ℝ (Fin 4)) B,
      letI : _ := bc
      ∃ (M : Type) (mt : TopologicalSpace M),
        letI : TopologicalSpace M := mt
        ∃ mc : ChartedSpace
            (ModelProd (EuclideanSpace ℝ (Fin 1))
              (ModelProd (EuclideanSpace ℝ (Fin 1))
                (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))) M,
          letI : _ := mc
          IsManifold TorusModel ∞ M ∧ Nonempty (M ≃ₜ Torus4) ∧
            IsManifold (𝓡 4) ∞ B ∧ SimplyConnectedSpace B ∧
            (∃ f : B → M, Function.Injective f ∧ IsLocalDiffeomorph (𝓡 4) TorusModel ∞ f) ∧
            ¬ ∃ g : B → EuclideanSpace ℝ (Fin 4),
              Function.Injective g ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g

-- A simply connected smooth domain embedding in the standard torus lifts
-- to its smooth universal cover. The lift is again an open smooth embedding.
def H2 : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) B],
    IsManifold (𝓡 4) ∞ B → SimplyConnectedSpace B →
    (∃ f : B → Torus4, Function.Injective f ∧ IsLocalDiffeomorph (𝓡 4) TorusModel ∞ f) →
    ∃ g : B → EuclideanSpace ℝ (Fin 4),
      Function.Injective g ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g

theorem main : H1 → H2 → OMA.S_mo_133797.ExoticFourTorus := by
  intro h1 h2
  obtain ⟨B, bt, bc, M, mt, mc, smooth, homeo, smoothB, sc, ⟨f, inj, localDiff⟩, obstruct⟩ := h1
  let _ : TopologicalSpace B := bt
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) B := bc
  let _ : TopologicalSpace M := mt
  let _ := mc
  refine ⟨M, mt, mc, smooth, homeo, ?_⟩
  rintro ⟨d⟩
  apply obstruct
  apply h2 B smoothB sc
  refine ⟨d ∘ f, d.toEquiv.injective.comp inj, ?_⟩
  intro x
  exact IsLocalDiffeomorphAt.comp (K := TorusModel) (P := Torus4)
    (localDiff x) (d.isLocalDiffeomorph (f x))

end OMA.R_mo_133797_R1
end

/- Lifting a smooth patch from the standard torus -/
section
section

open scoped ContinuousMap

lemma liftCircle {B : Type} [TopologicalSpace B] [SimplyConnectedSpace B]
    [LocallyPathConnectedSpace B] (f : C(B, Circle)) (b : B) :
    ∃ g : C(B, ℝ), Circle.exp ∘ g = f := by
  obtain ⟨r, hr⟩ := Circle.exp_surjective (f b)
  obtain ⟨g, hg, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f b r hr
  exact ⟨g, hg.2⟩
end

section

open Filter Topology Set
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
  {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  {I : ModelWithCorners 𝕜 E₁ H₁} {J : ModelWithCorners 𝕜 E₂ H₂}
  {K : ModelWithCorners 𝕜 E₃ H₃}
  {A D X : Type*} [TopologicalSpace A] [TopologicalSpace D] [TopologicalSpace X]
  [ChartedSpace H₁ A] [ChartedSpace H₂ D] [ChartedSpace H₃ X]
  {n : WithTop ℕ∞}

lemma localDiffeomorphAt_congr_near {f g : A → D} {x : A}
    (hf : IsLocalDiffeomorphAt I J n f x) (hfg : f =ᶠ[𝓝 x] g) :
    IsLocalDiffeomorphAt I J n g x := by
  obtain ⟨φ, hx, he⟩ := hf
  obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp hfg
  let r := φ.toOpenPartialHomeomorph.restrOpen U ho
  let ψ : PartialDiffeomorph I J A D n :=
    { toPartialEquiv := r.toPartialEquiv
      open_source := r.open_source
      open_target := r.open_target
      contMDiffOn_toFun := φ.contMDiffOn_toFun.mono fun _ h => h.1
      contMDiffOn_invFun := φ.contMDiffOn_invFun.mono fun _ h => h.1 }
  refine ⟨ψ, ⟨hx, hxU⟩, ?_⟩
  intro y hy
  exact (hU hy.2).symm.trans (he hy.1)

lemma localDiffeomorph_of_continuous_lift {p : D → X} {f : A → X} {g : A → D}
    (hp : IsLocalDiffeomorph J K n p)
    (hf : IsLocalDiffeomorph I K n f) (hg : Continuous g) (h : p ∘ g = f) :
    IsLocalDiffeomorph I J n g := by
  subst f
  intro x
  have hpx := hp (g x)
  apply localDiffeomorphAt_congr_near
    (IsLocalDiffeomorphAt.comp (K := J) (P := D) (hf x) hpx.localInverse_isLocalDiffeomorphAt)
  exact hpx.localInverse_eventuallyEq_left.comp_tendsto (hg.tendsto x)
end

section

open scoped Manifold ContDiff Topology

lemma localDiffeomorph_prodMap
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F E' F' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {H H' G G' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace G] [TopologicalSpace G']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
    {I' : ModelWithCorners 𝕜 E' H'} {J' : ModelWithCorners 𝕜 F' G'}
    {M M' N N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [TopologicalSpace N] [TopologicalSpace N']
    [ChartedSpace H M] [ChartedSpace H' M'] [ChartedSpace G N] [ChartedSpace G' N']
    {n : WithTop ℕ∞} {f : M → M'} {g : N → N'}
    (hf : IsLocalDiffeomorph I I' n f) (hg : IsLocalDiffeomorph J J' n g) :
    IsLocalDiffeomorph (I.prod J) (I'.prod J') n (Prod.map f g) := by
  intro x
  obtain ⟨φ, hφx, hφ⟩ := hf x.1
  obtain ⟨ψ, hψx, hψ⟩ := hg x.2
  let r : PartialDiffeomorph (I.prod J) (I'.prod J') (M × N) (M' × N') n :=
    { toPartialEquiv := φ.toPartialEquiv.prod ψ.toPartialEquiv
      open_source := φ.open_source.prod ψ.open_source
      open_target := φ.open_target.prod ψ.open_target
      contMDiffOn_toFun := φ.contMDiffOn_toFun.prodMap ψ.contMDiffOn_toFun
      contMDiffOn_invFun := φ.contMDiffOn_invFun.prodMap ψ.contMDiffOn_invFun }
  refine ⟨r, ⟨hφx, hψx⟩, ?_⟩
  intro y hy
  exact Prod.ext (hφ hy.1) (hψ hy.2)
end

section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace TorusLifting

private lemma smooth_angle_germ {F : Circle → ℝ} {z : Circle}
    (hc : ContinuousAt F z) (h : Circle.exp ∘ F =ᶠ[𝓝 z] id) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ F z := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let D : Circle → ℂ := fun w => (w : ℂ) / (z : ℂ)
  have hD : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ D z :=
    (show ContDiff ℝ ∞ (fun u : ℂ => u / (z : ℂ)) from contDiff_id.div_const _).contMDiff.contMDiffAt.comp z contMDiff_coe_sphere.contMDiffAt
  have hd : D z = 1 := by simp [D]
  have hlog : ContDiffAt ℝ ∞ Complex.log (D z) :=
    (Complex.contDiffAt_log (x := D z) (n := ∞) (by rw [hd]; exact Complex.one_mem_slitPlane)).restrict_scalars ℝ
  have hcand : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun w => F z + (Complex.log (D w)).im) z :=
    contMDiffAt_const.add (Complex.imCLM.contMDiff.contMDiffAt.comp z (hlog.contMDiffAt.comp z hD))
  apply hcand.congr_of_eventuallyEq
  have hsz : ∀ᶠ w in 𝓝 z, F w - F z ∈ Ioo (-Real.pi) Real.pi :=
    (hc.sub continuousAt_const).tendsto (by simpa using
      (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos))
  have hz : Circle.exp (F z) = z := h.eq_of_nhds
  filter_upwards [hsz, h] with w hw he
  change Circle.exp (F w) = w at he
  have hD' : D w = (Circle.exp (F w - F z) : ℂ) := by
    simp [D, Circle.exp_sub, he, hz]
  change F w = F z + (Complex.log (D w)).im
  rw [hD', Complex.log_im, Circle.arg_exp hw.1 hw.2.le]
  abel

theorem circle_exp_localDiff : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := by
  intro t
  obtain ⟨e, ht, he⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph t
  have hinv : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ e.symm e.target := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    apply smooth_angle_germ (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz))
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    simpa only [he, Function.comp_apply, id_eq] using e.right_inv hw
  refine ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := hinv }, ht, ?_⟩
  · change ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (e : ℝ → Circle) e.source
    rw [← he]
    exact contMDiff_circleExp.contMDiffOn
  · intro y _
    exact congrFun he y

end TorusLifting
end

section

open scoped Manifold ContDiff

namespace TorusLifting

noncomputable def torusCoordBridge :
    Diffeomorph (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)))) (𝓡 4)
      (ℝ × ℝ × ℝ × ℝ) (EuclideanSpace ℝ (Fin 4)) ∞ := by
  let e : (ℝ × ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod]
  erw [chartedSpaceSelf_prod (H := ℝ) (H' := ℝ)]
  erw [chartedSpaceSelf_prod (H := ℝ) (H' := ℝ × ℝ)]
  erw [chartedSpaceSelf_prod (H := ℝ) (H' := ℝ × ℝ × ℝ)]
  exact e.toDiffeomorph

end TorusLifting
end

section
open OMA.S_mo_133797
open scoped Manifold ContDiff Topology ContinuousMap

namespace TorusLifting

abbrev FourReals := ℝ × ℝ × ℝ × ℝ
noncomputable abbrev FourRealModel := (𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))))

theorem lift_standard_torus
    (bridge : Diffeomorph FourRealModel (𝓡 4) FourReals (EuclideanSpace ℝ (Fin 4)) ∞) :
    OMA.R_mo_133797_R1.H2 := by
  intro B _ _ _ sc h
  let _ := sc
  let _ : LocallyPathConnectedSpace B :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) B
  obtain ⟨f, hinj, hlocal⟩ := h
  let b : B := Classical.arbitrary B
  have fc := hlocal.contMDiff.continuous
  obtain ⟨g₁,h₁⟩ := liftCircle ⟨fun x => (f x).1, fc.fst⟩ b
  obtain ⟨g₂,h₂⟩ := liftCircle ⟨fun x => (f x).2.1, fc.snd.fst⟩ b
  obtain ⟨g₃,h₃⟩ := liftCircle ⟨fun x => (f x).2.2.1, fc.snd.snd.fst⟩ b
  obtain ⟨g₄,h₄⟩ := liftCircle ⟨fun x => (f x).2.2.2, fc.snd.snd.snd⟩ b
  let g : C(B, FourReals) := g₁.prodMk (g₂.prodMk (g₃.prodMk g₄))
  let p : FourReals → Torus4 := Prod.map Circle.exp (Prod.map Circle.exp (Prod.map Circle.exp Circle.exp))
  have heq : p ∘ g = f := by
    funext x
    exact Prod.ext (congrFun h₁ x) (Prod.ext (congrFun h₂ x) (Prod.ext (congrFun h₃ x) (congrFun h₄ x)))
  have pg : IsLocalDiffeomorph FourRealModel TorusModel ∞ p :=
    localDiffeomorph_prodMap circle_exp_localDiff (localDiffeomorph_prodMap circle_exp_localDiff
      (localDiffeomorph_prodMap circle_exp_localDiff circle_exp_localDiff))
  have gi : Function.Injective g := (heq ▸ hinj : Function.Injective (p ∘ g)).of_comp
  have gl := localDiffeomorph_of_continuous_lift pg hlocal g.continuous heq
  refine ⟨bridge ∘ g, bridge.injective.comp gi, ?_⟩
  intro x
  exact IsLocalDiffeomorphAt.comp (K := 𝓡 4) (P := EuclideanSpace ℝ (Fin 4))
    (gl x) (bridge.isLocalDiffeomorph (g x))

end TorusLifting
end

theorem OMA.coveringStep : OMA.R_mo_133797_R1.H2 :=
  TorusLifting.lift_standard_torus TorusLifting.torusCoordBridge
end

/- Euclidean and torus coordinates -/
section
open OMA.S_mo_133797
open scoped Manifold ContDiff

namespace ExoticTorus.PatchGlue

/-- Euclidean coordinates on a four-dimensional patch, expressed in the torus model. -/
noncomputable def modelBridge :
    Diffeomorph (𝓡 4) TorusModel (EuclideanSpace ℝ (Fin 4))
      (ModelProd (EuclideanSpace ℝ (Fin 1)) (ModelProd (EuclideanSpace ℝ (Fin 1))
        (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))) ∞ := by
  let L := EuclideanSpace ℝ (Fin 1)
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] L × L × L × L :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [L, Module.finrank_prod])
  unfold TorusModel
  rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod]
  exact e.toDiffeomorph

end ExoticTorus.PatchGlue

namespace ExoticTorus.PatchGlue

/-- A product of four stereographic circle charts gives a torus patch covering all of Euclidean four-space in coordinates. -/
theorem euclideanTorusPatch : ∃ u : EuclideanSpace ℝ (Fin 4) → Torus4,
    Function.Injective u ∧ IsLocalDiffeomorph (𝓡 4) TorusModel ∞ u := by
  let L := EuclideanSpace ℝ (Fin 1)
  let H := ModelProd L (ModelProd L (ModelProd L L))
  let p : Torus4 := (1, 1, 1, 1)
  let e := chartAt H p
  have hL (z : Circle) : (chartAt L z).target = Set.univ := by
    let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
    change (stereographic' 1 (-z)).target = Set.univ
    exact stereographic'_target _
  have ht : e.target = Set.univ := by
    change ((chartAt L p.1).target ×ˢ ((chartAt L p.2.1).target ×ˢ
      ((chartAt L p.2.2.1).target ×ˢ (chartAt L p.2.2.2).target))) = Set.univ
    simp [hL]
  let r : PartialDiffeomorph TorusModel TorusModel H Torus4 ∞ :=
    { toPartialEquiv := e.symm.toPartialEquiv
      open_source := e.symm.open_source
      open_target := e.symm.open_target
      contMDiffOn_toFun := contMDiffOn_chart_symm
      contMDiffOn_invFun := contMDiffOn_chart }
  have hi := (e.symm.isOpenEmbedding (by simpa using ht)).injective
  have h : IsLocalDiffeomorph TorusModel TorusModel ∞ e.symm := by
    intro y
    exact ⟨r, (by change y ∈ e.target; rw [ht]; trivial), fun _ _ => rfl⟩
  exact ⟨e.symm ∘ modelBridge, hi.comp modelBridge.injective,
    fun x ↦ IsLocalDiffeomorphAt.comp (K := TorusModel) (P := Torus4)
      (modelBridge.isLocalDiffeomorph x) (h _)⟩

end ExoticTorus.PatchGlue
end

/- Smooth gluing of open patches -/
section
open Set Topology IsManifold
open scoped Manifold ContDiff
noncomputable section
namespace ExoticTorus.PatchGlue

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H U V : Type*} [TopologicalSpace H] [TopologicalSpace U] [TopologicalSpace V]
  {K : ModelWithCorners 𝕜 G H} {I : ModelWithCorners 𝕜 E U} {J : ModelWithCorners 𝕜 F V}
  {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [ChartedSpace U A] [ChartedSpace V B] {n : WithTop ℕ∞}

/-- A member of the smooth atlas, with the smoothness of its two arrows bundled. -/
def chartDiff {e : OpenPartialHomeomorph A U} (h : e ∈ maximalAtlas I n A) :
    PartialDiffeomorph I I A U n where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas h
  contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas h

lemma memGroupoid (d : PartialDiffeomorph K K H H n) :
    d.toOpenPartialHomeomorph ∈ contDiffGroupoid n K := by
  have h := d.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    (I := K) d.contMDiffOn_toFun d.contMDiffOn_invFun
  simpa using (contDiffGroupoid n K).compatible_of_mem_maximalAtlas
    ((contDiffGroupoid n K).id_mem_maximalAtlas) h

variable [Nonempty H] {i : A → X} {j : B → X}

/-- An actual smooth transition between two open patches makes their extended charts compatible.
The graph equation says precisely which pairs represent the same point. -/
lemma crossCompatible (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (p : PartialDiffeomorph I K A H n) (q : PartialDiffeomorph J K B H n)
    (s : PartialDiffeomorph I J A B n)
    (hs : ∀ a b, i a = j b ↔ a ∈ s.source ∧ s a = b) :
    ((p.toOpenPartialHomeomorph.lift_openEmbedding hi).symm.trans
      (q.toOpenPartialHomeomorph.lift_openEmbedding hj)) ∈ contDiffGroupoid n K := by
  let d := (p.symm.trans s).trans q
  apply (contDiffGroupoid n K).mem_of_eqOnSource (memGroupoid d)
  constructor
  · ext z
    change (z ∈ p.target ∧ i (p.invFun z) ∈ j '' q.source) ↔
      (z ∈ p.target ∧ p.invFun z ∈ s.source) ∧ s (p.invFun z) ∈ q.source
    constructor
    · rintro ⟨hz, b, hb, he⟩
      obtain ⟨hx, rfl⟩ := (hs _ _).mp he.symm
      exact ⟨⟨hz, hx⟩, hb⟩
    · rintro ⟨⟨hz, hx⟩, hb⟩
      exact ⟨hz, _, hb, ((hs _ _).mpr ⟨hx, rfl⟩).symm⟩
  · intro z hz
    obtain ⟨_, b, hb, he⟩ : z ∈ p.target ∧ i (p.invFun z) ∈ j '' q.source := hz
    obtain ⟨_, rfl⟩ := (hs _ _).mp he.symm
    change (q.toOpenPartialHomeomorph.lift_openEmbedding hj) (i (p.invFun z)) = q (s (p.invFun z))
    rw [← he]
    exact q.toOpenPartialHomeomorph.lift_openEmbedding_apply hj

lemma sameCompatible (hi : IsOpenEmbedding i)
    (p q : PartialDiffeomorph I K A H n) :
    ((p.toOpenPartialHomeomorph.lift_openEmbedding hi).symm.trans
      (q.toOpenPartialHomeomorph.lift_openEmbedding hi)) ∈ contDiffGroupoid n K := by
  rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
  exact memGroupoid (p.symm.trans q)

omit [TopologicalSpace X] in
lemma reverseGraph (s : PartialDiffeomorph I J A B n)
    (hs : ∀ a b, i a = j b ↔ a ∈ s.source ∧ s a = b) :
    ∀ b a, j b = i a ↔ b ∈ s.symm.source ∧ s.symm b = a := by
  intro b a
  constructor
  · intro h
    obtain ⟨ha, rfl⟩ := (hs a b).mp h.symm
    exact ⟨s.map_source ha, s.left_inv ha⟩
  · rintro ⟨hb, rfl⟩
    exact ((hs _ _).mpr ⟨s.map_target hb, s.right_inv hb⟩).symm


abbrev chartsOfCover (S : Set (OpenPartialHomeomorph X H))
    (cover : ∀ x : X, ∃ e ∈ S, x ∈ e.source) : ChartedSpace H X where
  atlas := S
  chartAt x := (cover x).choose
  mem_chart_source x := (cover x).choose_spec.2
  chart_mem_atlas x := (cover x).choose_spec.1

lemma patchLocal [ChartedSpace H X] [IsManifold K n X] (hi : IsOpenEmbedding i)
    (P : A → PartialDiffeomorph I K A H n) (hP : ∀ a, a ∈ (P a).source)
    (mem : ∀ a, (P a).toOpenPartialHomeomorph.lift_openEmbedding hi ∈ atlas H X) :
    IsLocalDiffeomorph I K n i := by
  intro a
  let p := P a
  let q := chartDiff (subset_maximalAtlas (I := K) (n := n) (mem a))
  refine ⟨p.trans q.symm, ⟨hP a, p.map_source (hP a)⟩, ?_⟩
  intro y hy
  change i y = i (p.invFun (p y))
  exact congrArg i (p.left_inv hy.1).symm

/-- Glue two smooth manifolds along their open overlap, on an already specified topological
space. Either patch may use a different model from the glued atlas. -/
theorem glue (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (cover : ∀ x, x ∈ range i ∪ range j)
    (P : A → PartialDiffeomorph I K A H n) (hP : ∀ a, a ∈ (P a).source)
    (Q : B → PartialDiffeomorph J K B H n) (hQ : ∀ b, b ∈ (Q b).source)
    (s : PartialDiffeomorph I J A B n)
    (hs : ∀ a b, i a = j b ↔ a ∈ s.source ∧ s a = b) :
    ∃ newCharts : ChartedSpace H X, letI := newCharts
      IsManifold K n X ∧ IsLocalDiffeomorph I K n i ∧ IsLocalDiffeomorph J K n j := by
  let left a := (P a).toOpenPartialHomeomorph.lift_openEmbedding hi
  let right b := (Q b).toOpenPartialHomeomorph.lift_openEmbedding hj
  let S := range left ∪ range right
  have covered (x : X) : ∃ e ∈ S, x ∈ e.source := by
    rcases cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨left a, Or.inl ⟨a, rfl⟩, a, hP a, rfl⟩
    · exact ⟨right b, Or.inr ⟨b, rfl⟩, b, hQ b, rfl⟩
  let c : ChartedSpace H X := chartsOfCover S covered
  have : IsManifold K n X := by
    refine { compatible := ?_ }
    intro e e' he he'
    change e ∈ S at he
    change e' ∈ S at he'
    rcases he with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases he' with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · exact sameCompatible hi (P a) (P a')
    · exact crossCompatible hi hj (P a) (Q b') s hs
    · exact crossCompatible hj hi (Q b) (P a') s.symm (reverseGraph s hs)
    · exact sameCompatible hj (Q b) (Q b')
  refine ⟨c, inferInstance, patchLocal hi P hP ?_, patchLocal hj Q hQ ?_⟩
  · exact fun a ↦ Or.inl ⟨a, rfl⟩
  · exact fun b ↦ Or.inr ⟨b, rfl⟩


/-- The overlap with an ordinary open region, for an embedding which is smooth there. -/
lemma collarTransition [ChartedSpace V X] [Nonempty A] (hi : IsOpenEmbedding i)
    (W : TopologicalSpace.Opens X) (hW : Nonempty W)
    (regular : ∀ a, i a ∈ W → IsLocalDiffeomorphAt I J ∞ i a) :
    ∃ s : PartialDiffeomorph I J A W ∞,
      ∀ a (w : W), i a = w.val ↔ a ∈ s.source ∧ s a = w := by
  let u := hi.toOpenPartialHomeomorph i
  let v := W.openPartialHomeomorphSubtypeCoe hW
  let t := u.trans v.symm
  have us : u.source = univ := hi.toOpenPartialHomeomorph_source i
  have vt : v.target = W := W.openPartialHomeomorphSubtypeCoe_target hW
  have uf : (u : A → X) = i := hi.toOpenPartialHomeomorph_apply i
  have src (a : A) : a ∈ t.source ↔ i a ∈ W := by
    simp [t, us, vt, uf]
  have graph (a : A) (ha : a ∈ t.source) : (t a : X) = i a := by
    change v (v.symm (u a)) = i a
    have h : u a ∈ v.target := ha.2
    rw [v.right_inv h, uf]
  have invgraph (w : W) (hw : w ∈ t.target) : i (t.symm w) = (w : X) := by
    rw [← graph (t.symm w) (t.map_target hw), t.right_inv hw]
  refine ⟨{ toPartialEquiv := t.toPartialEquiv
            open_source := t.open_source
            open_target := t.open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_⟩
  · intro a ha
    apply ContMDiffWithinAt.subtypeVal_comp_iff W (t : A → W) _ _ |>.mp
    exact (regular a ((src a).mp ha)).contMDiffAt.contMDiffWithinAt.congr
      (fun y hy ↦ graph y hy) (graph a ha)
  · intro w hw
    let a := t.symm w
    have ident : i a = (w : X) := invgraph w hw
    have hloc := regular a (ident ▸ w.property)
    have hd := hloc.localInverse_contMDiffAt
    rw [ident] at hd
    apply ((contMDiffAt_subtype_iff (U := W)).mpr hd).contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hw
    have hn : Subtype.val ⁻¹' hloc.localInverse.source ∈ nhds w := by
      apply continuous_subtype_val.tendsto w
      rw [← ident]
      exact hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with y hy hy'
    exact hi.injective ((invgraph y hy).trans (hloc.localInverse_right_inv hy').symm)
  · intro a w
    change i a = w.val ↔ a ∈ t.source ∧ t a = w
    constructor
    · intro he
      have ha := (src a).mpr (he ▸ w.property)
      exact ⟨ha, Subtype.ext ((graph a ha).trans he)⟩
    · rintro ⟨ha, rfl⟩
      exact (graph a ha).symm

end ExoticTorus.PatchGlue
end
end

/- Insertion of a smoothing standard outside a compact core -/
section
open Set Topology IsManifold
open scoped Manifold ContDiff

namespace ExoticTorus.PatchGlue
open OMA.S_mo_133797

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev TModelSpace := ModelProd (EuclideanSpace ℝ (Fin 1)) (ModelProd (EuclideanSpace ℝ (Fin 1))
  (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))

/-- A smoothing of topological Euclidean four-space with a standard end, containing a smooth
obstruction to embedding the whole open manifold into ordinary Euclidean four-space. -/
def ObstructedStandardEnd : Prop :=
  ∃ (B : Type) (bt : TopologicalSpace B),
    letI := bt
    ∃ bc : ChartedSpace E4 B, letI := bc
      IsManifold (𝓡 4) ∞ B ∧
      (∃ (h : B ≃ₜ E4) (C : Set B), IsCompact C ∧
        ∀ b, b ∉ C → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ h b) ∧
      ¬ ∃ g : B → E4, Function.Injective g ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g

theorem torus_of_obstructed_standard_end (hyp : ObstructedStandardEnd) :
    OMA.R_mo_133797_R1.H1 := by
  obtain ⟨B, bt, bc, smooth, ⟨h, C, compact, regular⟩, obstruction⟩ := hyp
  let _ := bt
  let _ := bc
  let _ := smooth
  have hb : Nonempty B := ⟨h.symm 0⟩
  have sc : SimplyConnectedSpace B := h.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨u, hu, hd⟩ := euclideanTorusPatch
  let i : B → Torus4 := u ∘ h
  have hi : IsOpenEmbedding i := (hd.isLocalHomeomorph.isOpenEmbedding_of_injective hu).comp
    h.isOpenEmbedding
  let W : TopologicalSpace.Opens Torus4 :=
    ⟨(i '' C)ᶜ, (compact.image hi.continuous).isClosed.isOpen_compl⟩
  have hW : Nonempty W := by
    obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr (compact.image h.continuous).ne_univ
    refine ⟨⟨i (h.symm z), ?_⟩⟩
    rintro ⟨b, hbC, heq⟩
    apply hz
    exact ⟨b, hbC, (congrArg h (hi.injective heq)).trans (h.apply_symm_apply z)⟩
  have hj : IsOpenEmbedding (Subtype.val : W → Torus4) := W.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨s, hs⟩ := collarTransition hi W hW (J := TorusModel) (I := 𝓡 4) (by
    intro b hw
    have h1 := regular b (fun hbC ↦ hw ⟨b, hbC, rfl⟩)
    exact h1.comp (K := TorusModel) (P := Torus4) (hd (h b)))
  let P (b : B) := (chartDiff (chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) b)).trans
    modelBridge.toPartialDiffeomorph
  let Q (w : W) := chartDiff (chart_mem_maximalAtlas (I := TorusModel) (n := ∞) w)
  have hP (b : B) : b ∈ (P b).source := ⟨mem_chart_source _ _, Set.mem_univ _⟩
  have hQ (w : W) : w ∈ (Q w).source := mem_chart_source _ _
  have covered (x : Torus4) : x ∈ range i ∪ range (Subtype.val : W → Torus4) := by
    by_cases hx : x ∈ i '' C
    · obtain ⟨b, _, rfl⟩ := hx
      exact Or.inl ⟨b, rfl⟩
    · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨c, hM, fi, _⟩ := glue hi hj covered P hP Q hQ s hs
  refine ⟨B, bt, bc, Torus4, inferInstance, c, hM, ⟨Homeomorph.refl _⟩, smooth, sc, ?_, obstruction⟩
  exact ⟨i, hi.injective, fi⟩

end ExoticTorus.PatchGlue
end

/- Nonembedding of a compact core persists in an open puncture -/
section
open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace

namespace CompactCoreTransfer

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev StdSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1

-- A chart inverse with all of Euclidean space as its domain.
lemma euclidean_sphere_patch :
    ∃ j : E4 → StdSphere, Injective j ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ j := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (4+1))) = 4+1) := ⟨finrank_euclideanSpace_fin⟩
  have hp : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  obtain ⟨x, hx⟩ := hp
  let p : StdSphere := ⟨x, hx⟩
  let e := chartAt E4 p
  have ht : e.target = univ := by
    change (stereographic' 4 (-p)).target = univ
    exact stereographic'_target _
  refine ⟨e.symm, ?_, ?_⟩
  · exact (e.symm.isOpenEmbedding (by simpa using ht)).injective
  · let r : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 StdSphere ∞ :=
      { toPartialEquiv := e.symm.toPartialEquiv
        open_source := e.symm.open_source
        open_target := e.symm.open_target
        contMDiffOn_toFun := contMDiffOn_chart_symm
        contMDiffOn_invFun := contMDiffOn_chart }
    intro y
    exact ⟨r, (by change y ∈ e.target; rw [ht]; trivial), fun _ _ => rfl⟩

variable {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace C] [ChartedSpace H C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M]

-- The condition spells out the classical differential-topological notion of
-- a smooth embedding, including domains with a boundary model.
def SmoothEmbeddingInto {P : Type*} [TopologicalSpace P] [ChartedSpace E4 P]
    (k : C → P) : Prop :=
  ContMDiff I (𝓡 4) ∞ k ∧ Topology.IsEmbedding k ∧
    ∀ c, Injective (mfderiv I (𝓡 4) k c)

lemma smoothEmbedding_postcomp_localDiffeo {P : Type*} [TopologicalSpace P] [ChartedSpace E4 P]
    {k : C → M} (hk : SmoothEmbeddingInto (I := I) k) {g : M → P}
    (hi : Injective g) (hg : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g) :
    SmoothEmbeddingInto (I := I) (g ∘ k) := by
  obtain ⟨hs, he, hd⟩ := hk
  refine ⟨hg.contMDiff.comp hs,
    (hg.isLocalHomeomorph.isOpenEmbedding_of_injective hi).isEmbedding.comp he, fun c => ?_⟩
  rw [mfderiv_comp c ((hg (k c)).mdifferentiableAt (by simp)) (hs.contMDiffAt.mdifferentiableAt (by simp))]
  exact ((hg (k c)).mfderivToContinuousLinearEquiv (by simp)).injective.comp (hd c)

lemma smoothEmbedding_into_open {k : C → M} (hk : SmoothEmbeddingInto (I := I) k)
    (U : Opens M) (h : ∀ c, k c ∈ U) :
    SmoothEmbeddingInto (I := I) (fun c => (⟨k c, h c⟩ : U)) := by
  let ku : C → U := fun c => ⟨k c, h c⟩
  obtain ⟨hs, he, hd⟩ := hk
  have hku : ContMDiff I (𝓡 4) ∞ ku := (ContMDiff.subtypeVal_comp_iff U ku).mp hs
  refine ⟨hku, Topology.IsEmbedding.of_comp hku.continuous continuous_subtype_val he, fun c => ?_⟩
  have hv : ContMDiff (𝓡 4) (𝓡 4) ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  have hc := mfderiv_comp c (hv.contMDiffAt.mdifferentiableAt (by simp)) (hku.contMDiffAt.mdifferentiableAt (by simp))
  have hir : Injective (mfderiv I (𝓡 4) (Subtype.val ∘ ku : C → M) c) := hd c
  rw [hc] at hir
  intro a b hab
  apply hir
  exact congrArg (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) (ku c)) hab

-- If a compact core of an exotic sphere cannot embed in standard S⁴, any
-- open exterior containing that core fails the Euclidean embedding condition
-- used in H1. No collar theorem is needed to obtain this implication.
theorem obstruction_of_core_in_open {k : C → M}
    (hk : SmoothEmbeddingInto (I := I) k) (U : Opens M) (h : ∀ c, k c ∈ U)
    (obstruction : ¬ ∃ F : C → StdSphere, SmoothEmbeddingInto (I := I) F) :
    ¬ ∃ g : U → E4, Injective g ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g := by
  obtain ⟨j, hj, hjd⟩ := euclidean_sphere_patch
  rintro ⟨g, hg, hgd⟩
  apply obstruction
  have eg := smoothEmbedding_postcomp_localDiffeo (smoothEmbedding_into_open hk U h) hg hgd
  exact ⟨_, smoothEmbedding_postcomp_localDiffeo eg hj hjd⟩

-- A topological four-sphere with one point removed is homeomorphic to ℝ⁴.
noncomputable def punctureHomeomorph {S : Type*} [TopologicalSpace S]
    (e : S ≃ₜ StdSphere) (p : S) : ({p}ᶜ : Set S) ≃ₜ E4 := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (4+1))) = 4+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let φ := stereographic' 4 (e p)
  have hs : e '' ({p}ᶜ : Set S) = φ.source := by
    rw [image_compl_eq e.bijective, image_singleton]
    exact (stereographic'_source _).symm
  exact (e.image _).trans ((Homeomorph.setCongr hs).trans
    (φ.toHomeomorphSourceTarget.trans ((Homeomorph.setCongr (stereographic'_target _)).trans
      (Homeomorph.Set.univ E4))))

theorem puncture_obstruction [T1Space M] (e : M ≃ₜ StdSphere) (p : M) {k : C → M}
    (hk : SmoothEmbeddingInto (I := I) k) (h : ∀ c, k c ≠ p)
    (obstruction : ¬ ∃ F : C → StdSphere, SmoothEmbeddingInto (I := I) F) :
    let U : Opens M := ⟨{p}ᶜ, isClosed_singleton.isOpen_compl⟩
    SimplyConnectedSpace U ∧
      ¬ ∃ g : U → E4, Injective g ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g := by
  dsimp only
  exact ⟨(punctureHomeomorph e p).toHomotopyEquiv.simplyConnectedSpace,
    obstruction_of_core_in_open hk ⟨{p}ᶜ, isClosed_singleton.isOpen_compl⟩ h obstruction⟩

end CompactCoreTransfer
end

/- Radial extension with prescribed boundary values -/
section
/-! Extend a unit-sphere homeomorphism over a closed ball, with its prescribed
boundary values. This is the topological gluing step for the four-torus. -/

open Metric Set
namespace TorusBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "S" => sphere (0 : E) 1
local notation "D" => closedBall (0 : E) 1

private noncomputable def direction (x : E) (hx : x ≠ 0) : S :=
  ⟨‖x‖⁻¹ • x, by simp [norm_smul, norm_ne_zero_iff.mpr hx]⟩

private noncomputable def radial (h : S ≃ₜ S) (x : E) : E := by
  classical
  exact if hx : x = 0 then 0 else ‖x‖ • (h (direction x hx) : E)

private lemma radial_norm (h : S ≃ₜ S) (x : E) : ‖radial h x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, radial]
  · have hu := mem_sphere_zero_iff_norm.mp (h (direction x hx)).property
    simp [radial, hx, norm_smul, hu]

private lemma radial_continuous (h : S ≃ₜ S) : Continuous (radial h) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro y hy
    simpa [show radial h 0 = 0 by simp [radial], dist_zero_right, radial_norm] using hy
  · have hU : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
    apply ContinuousWithinAt.continuousAt _ (hU.mem_nhds hx)
    apply ContinuousOn.continuousWithinAt _ hx
    rw [continuousOn_iff_continuous_domRestrict]
    let dir : ({0}ᶜ : Set E) → S := fun z => direction z.1 z.2
    have hc : Continuous dir := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.norm.inv₀ (fun z => norm_ne_zero_iff.mpr z.2)).smul
        continuous_subtype_val
    have hc' := continuous_subtype_val.norm.smul
      (continuous_subtype_val.comp (h.continuous.comp hc))
    convert hc' using 1
    funext z
    change radial h z.val = ‖z.val‖ • (h (direction z.val z.property) : E)
    exact dif_neg z.property

private lemma radial_left_inv (h : S ≃ₜ S) (x : E) : radial h.symm (radial h x) = x := by
  by_cases hx : x = 0
  · simp [hx, radial]
  · have hnorm := norm_ne_zero_iff.mpr hx
    have hy : radial h x ≠ 0 := norm_ne_zero_iff.mp (by simpa [radial_norm] using hnorm)
    have hd : direction (radial h x) hy = h (direction x hx) := by
      apply Subtype.ext
      change ‖radial h x‖⁻¹ • radial h x = _
      rw [radial_norm]
      simp [radial, hx, smul_smul, hnorm]
    rw [radial, dif_neg hy, hd, h.symm_apply_apply, radial_norm]
    simp [direction, smul_smul, hnorm]

private noncomputable def diskMap (h : S ≃ₜ S) (x : D) : D :=
  ⟨radial h x.val, by
    rw [mem_closedBall, dist_zero_right, radial_norm]
    exact mem_closedBall_zero_iff.mp x.property⟩

private lemma diskMap_continuous (h : S ≃ₜ S) : Continuous (diskMap h) :=
  ((radial_continuous h).comp continuous_subtype_val).subtype_mk _

/-- Radial extension of a boundary homeomorphism to the closed unit ball. -/
noncomputable def extend (h : S ≃ₜ S) : D ≃ₜ D where
  toFun := diskMap h
  invFun := diskMap h.symm
  left_inv x := Subtype.ext (radial_left_inv h x.val)
  right_inv x := Subtype.ext (radial_left_inv h.symm x.val)
  continuous_toFun := diskMap_continuous h
  continuous_invFun := diskMap_continuous h.symm

/-- The extension agrees pointwise with the prescribed boundary identification. -/
theorem extend_boundary (h : S ≃ₜ S) (u : S) :
    ((extend h ⟨u.1, sphere_subset_closedBall u.property⟩ : D) : E) = (h u : E) := by
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have hu0 : u.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hd : direction u.1 hu0 = u := by ext; simp [direction, hu]
  change radial h u.1 = _
  simp [radial, hu0, hd, hu]

end TorusBoundary
end

/- Pasting homeomorphisms on a closed cover -/
section
open Set Function

namespace ClosedPasting

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {A B : Set X} {C D : Set Y}

private noncomputable def paste (cover : ∀ x, x ∈ A ∨ x ∈ B)
    (e : A ≃ₜ C) (f : B ≃ₜ D) (x : X) : Y := by
  classical
  exact if hx : x ∈ A then (e ⟨x, hx⟩ : Y) else (f ⟨x, (cover x).resolve_left hx⟩ : Y)

private theorem paste_left (cover : ∀ x, x ∈ A ∨ x ∈ B)
    (e : A ≃ₜ C) (f : B ≃ₜ D) (x : A) :
    paste cover e f x = (e x : Y) := by
  classical
  simp [paste, x.property]

private theorem paste_right (cover : ∀ x, x ∈ A ∨ x ∈ B)
    (e : A ≃ₜ C) (f : B ≃ₜ D)
    (agree : ∀ (x : X) (ha : x ∈ A) (hb : x ∈ B), (e ⟨x, ha⟩ : Y) = (f ⟨x, hb⟩ : Y))
    (x : B) : paste cover e f x = (f x : Y) := by
  classical
  by_cases hx : (x : X) ∈ A
  · simpa [paste, hx] using agree x hx x.property
  · simp [paste, hx]

private theorem continuous_paste (hA : IsClosed A) (hB : IsClosed B)
    (cover : ∀ x, x ∈ A ∨ x ∈ B) (e : A ≃ₜ C) (f : B ≃ₜ D)
    (agree : ∀ (x : X) (ha : x ∈ A) (hb : x ∈ B), (e ⟨x, ha⟩ : Y) = (f ⟨x, hb⟩ : Y)) :
    Continuous (paste cover e f) := by
  have left : ContinuousOn (paste cover e f) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun x => (paste_left cover e f x).symm
  have right : ContinuousOn (paste cover e f) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp f.continuous).congr fun x => (paste_right cover e f agree x).symm
  have hu : A ∪ B = univ := eq_univ_of_forall cover
  simpa [hu, continuousOn_univ] using left.union_of_isClosed right hA hB

/-- Pasting two homeomorphisms on closed pieces. The last hypothesis says the
left map carries the overlap onto the overlap, which is needed for injectivity. -/
theorem exists_homeomorph (hA : IsClosed A) (hB : IsClosed B)
    (hC : IsClosed C) (hD : IsClosed D)
    (src : ∀ x, x ∈ A ∨ x ∈ B) (tgt : ∀ y, y ∈ C ∨ y ∈ D)
    (e : A ≃ₜ C) (f : B ≃ₜ D)
    (agree : ∀ (x : X) (ha : x ∈ A) (hb : x ∈ B), (e ⟨x, ha⟩ : Y) = (f ⟨x, hb⟩ : Y))
    (overlap : ∀ x : A, (e x : Y) ∈ D → (x : X) ∈ B) :
    ∃ H : X ≃ₜ Y, (∀ x : A, H x = (e x : Y)) ∧ (∀ x : B, H x = (f x : Y)) := by
  have inverseAgree (y : Y) (hc : y ∈ C) (hd : y ∈ D) :
      (e.symm ⟨y, hc⟩ : X) = (f.symm ⟨y, hd⟩ : X) := by
    let x := e.symm ⟨y, hc⟩
    have hb : (x : X) ∈ B := overlap x (by simpa [x] using hd)
    have same : f ⟨x, hb⟩ = ⟨y, hd⟩ := Subtype.ext (by simpa [x] using (agree x x.property hb).symm)
    have eq := congrArg f.symm same
    simpa [x] using congrArg Subtype.val eq
  let H : X ≃ₜ Y :=
    { toFun := paste src e f
      invFun := paste tgt e.symm f.symm
      left_inv := by
        intro x
        rcases src x with ha | hb
        · rw [paste_left src e f ⟨x, ha⟩, paste_left tgt e.symm f.symm (e ⟨x, ha⟩)]
          simp
        · rw [paste_right src e f agree ⟨x, hb⟩, paste_right tgt e.symm f.symm inverseAgree (f ⟨x, hb⟩)]
          simp
      right_inv := by
        intro y
        rcases tgt y with hc | hd
        · rw [paste_left tgt e.symm f.symm ⟨y, hc⟩, paste_left src e f (e.symm ⟨y, hc⟩)]
          simp
        · rw [paste_right tgt e.symm f.symm inverseAgree ⟨y, hd⟩, paste_right src e f agree (f.symm ⟨y, hd⟩)]
          simp
      continuous_toFun := continuous_paste hA hB src e f agree
      continuous_invFun := continuous_paste hC hD tgt e.symm f.symm inverseAgree }
  exact ⟨H, paste_left src e f, paste_right src e f agree⟩

end ClosedPasting
end

/- Straightening the compact core relative to its exterior -/
section
open Set Metric Function

namespace ClosedPasting

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A B : Set X}
local notation "D" => closedBall (0 : E) 1
local notation "S" => sphere (0 : E) 1
local notation "O" => (fun y : E => ‖y‖) ⁻¹' (Set.Ici (1 : ℝ))

private noncomputable def seamHomeo {T : Set E}
    (e : A ≃ₜ T) (inside : S ⊆ T)
    (h : ∀ a : A, (a : X) ∈ B ↔ ‖(e a : E)‖ = 1) :
    (A ∩ B : Set X) ≃ₜ S where
  toFun z := ⟨e ⟨z.1, z.2.1⟩, mem_sphere_zero_iff_norm.mpr ((h _).mp z.2.2)⟩
  invFun u := ⟨e.symm ⟨u.1, inside u.2⟩,
    (e.symm ⟨u.1, inside u.2⟩).2,
    (h _).mpr (by simp only [e.apply_symm_apply]; exact mem_sphere_zero_iff_norm.mp u.2)⟩
  left_inv z := by ext; simp
  right_inv u := by ext; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_subtype_val.comp (e.continuous.comp _)
    exact continuous_subtype_val.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_subtype_val.comp (e.symm.continuous.comp _)
    exact continuous_subtype_val.subtype_mk _

private theorem extend_preserves_boundary_back (h : S ≃ₜ S) (x : D)
    (hx : ‖(TorusBoundary.extend h x : E)‖ = 1) : ‖(x : E)‖ = 1 := by
  let v : S := ⟨(TorusBoundary.extend h x : E), mem_sphere_zero_iff_norm.mpr hx⟩
  let u := h.symm v
  let w : D := ⟨u.1, sphere_subset_closedBall u.2⟩
  have same : TorusBoundary.extend h w = TorusBoundary.extend h x := by
    apply Subtype.ext
    calc
      _ = (h u : E) := TorusBoundary.extend_boundary h u
      _ = _ := by simp [u, v]
  rw [← (TorusBoundary.extend h).injective same]
  exact mem_sphere_zero_iff_norm.mp u.2

/-- Glue arbitrary boundary-preserving parametrizations of the two closed pieces.
The interior coordinate is adjusted using the Alexander extension, so the outer
coordinate is retained point by point. No agreement of the given coordinates
on the boundary is required. -/
theorem disk_exterior_pasting (hA : IsClosed A) (hB : IsClosed B)
    (src : ∀ x, x ∈ A ∨ x ∈ B) (inn : A ≃ₜ D) (out : B ≃ₜ O)
    (innerSeam : ∀ a : A, (a : X) ∈ B ↔ ‖(inn a : E)‖ = 1)
    (outerSeam : ∀ b : B, (b : X) ∈ A ↔ ‖(out b : E)‖ = 1) :
    ∃ H : X ≃ₜ E, ∀ b : B, H b = (out b : E) := by
  let eA := seamHomeo inn sphere_subset_closedBall innerSeam
  have so : S ⊆ O := fun _ h => le_of_eq (mem_sphere_zero_iff_norm.mp h).symm
  let eB := seamHomeo out so outerSeam
  let flip : (A ∩ B : Set X) ≃ₜ (B ∩ A : Set X) := Homeomorph.setCongr (inter_comm A B)
  let h := eA.symm.trans (flip.trans eB)
  let e := inn.trans (TorusBoundary.extend h)
  have co : IsClosed O := isClosed_le continuous_const continuous_norm
  have tgt (y : E) : y ∈ D ∨ y ∈ O := by
    by_cases hy : ‖y‖ ≤ 1
    · exact Or.inl (mem_closedBall_zero_iff.mpr hy)
    · exact Or.inr (le_of_not_ge hy)
  have agree (x : X) (ha : x ∈ A) (hb : x ∈ B) : (e ⟨x, ha⟩ : E) = (out ⟨x, hb⟩ : E) := by
    let z : (A ∩ B : Set X) := ⟨x, ha, hb⟩
    let u := eA z
    calc
      _ = (h u : E) := TorusBoundary.extend_boundary h u
      _ = (eB (flip z) : E) := by simp [h, u]
      _ = _ := rfl
  have seam (x : A) (hx : (e x : E) ∈ O) : (x : X) ∈ B := by
    apply (innerSeam x).mpr
    apply extend_preserves_boundary_back h (inn x)
    exact le_antisymm (mem_closedBall_zero_iff.mp (e x).2) hx
  obtain ⟨H, _, hright⟩ := exists_homeomorph hA hB isClosed_closedBall co src tgt e out agree seam
  exact ⟨H, hright⟩

end ClosedPasting
end

/- Smoothness of the resulting parametrization at infinity -/
section
open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace ClosedPasting

abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E4 X]
variable {A B : Set X}

theorem standard_end_pasting
    (core : IsCompact A) (exterior : IsClosed B) (cover : ∀ x, x ∈ A ∨ x ∈ B)
    (inn : A ≃ₜ closedBall (0 : E4) 1)
    (out : B ≃ₜ ((fun y : E4 => ‖y‖) ⁻¹' Set.Ici (1 : ℝ)))
    (innerSeam : ∀ a : A, (a : X) ∈ B ↔ ‖(inn a : E4)‖ = 1)
    (outerSeam : ∀ b : B, (b : X) ∈ A ↔ ‖(out b : E4)‖ = 1)
    (F : X → E4) (externalCoord : ∀ b : B, F b = (out b : E4))
    (regular : ∀ x, x ∉ A → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ F x) :
    ∃ H : X ≃ₜ E4, (∀ b : B, H b = F b) ∧
      ∀ x, x ∉ A → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ H x := by
  obtain ⟨H, hH⟩ := disk_exterior_pasting core.isClosed exterior cover inn out innerSeam outerSeam
  have same (b : B) : H b = F b := (hH b).trans (externalCoord b).symm
  refine ⟨H, same, fun x hx => localDiffeomorphAt_congr_near (regular x hx) ?_⟩
  filter_upwards [core.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact (same ⟨y, (cover y).resolve_left hy⟩).symm

end ClosedPasting
end

/- Inversion on the punctured coordinate cap -/
section
open EuclideanGeometry Set Topology
open scoped Manifold ContDiff

noncomputable section
namespace ExoticTorus.InvertedEnd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inversion is a smooth partial diffeomorphism on punctured Euclidean space. -/
def invert (c : E) {R : ℝ} (hR : 0 < R) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ := by
  have hv : ∀ x ∈ ({c} : Set E)ᶜ, inversion c R x ∈ ({c} : Set E)ᶜ := by
    intro x hx
    exact fun he ↦ hx ((inversion_eq_center hR.ne').mp he)
  have hd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (inversion c R) ({c} : Set E)ᶜ := by
    apply ContDiffOn.contMDiffOn
    exact contDiffOn_const.inversion contDiffOn_const contDiffOn_id (fun _ hx ↦ hx)
  exact {
    toFun := inversion c R
    invFun := inversion c R
    source := ({c} : Set E)ᶜ
    target := ({c} : Set E)ᶜ
    map_source' := hv
    map_target' := hv
    left_inv' := fun x _ ↦ inversion_inversion c hR.ne' x
    right_inv' := fun x _ ↦ inversion_inversion c hR.ne' x
    open_source := isClosed_singleton.isOpen_compl
    open_target := isClosed_singleton.isOpen_compl
    contMDiffOn_toFun := hd
    contMDiffOn_invFun := hd }

theorem inversionLocal (c : E) {R : ℝ} (hR : 0 < R) {x : E} (hx : x ≠ c) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (inversion c R) x :=
  ⟨invert c hR, hx, fun _ _ ↦ rfl⟩

/-- Inversion in a sphere sends its punctured closed ball onto its closed exterior. -/
def puncturedBallExterior (c : E) {R : ℝ} (hR : 0 < R) :
    {x : E // x ≠ c ∧ dist x c ≤ R} ≃ₜ {y : E // R ≤ dist y c} := by
  let F (x : {x : E // x ≠ c ∧ dist x c ≤ R}) : {y : E // R ≤ dist y c} :=
    ⟨inversion c R x.val, by
      rw [dist_inversion_center, le_div_iff₀ (dist_pos.mpr x.property.1)]
      simpa only [sq] using mul_le_mul_of_nonneg_left x.property.2 hR.le⟩
  let G (y : {y : E // R ≤ dist y c}) : {x : E // x ≠ c ∧ dist x c ≤ R} :=
    ⟨inversion c R y.val, by
      have hy := hR.trans_le y.property
      constructor
      · exact fun he ↦ (dist_pos.mp hy) ((inversion_eq_center hR.ne').mp he)
      · rw [dist_inversion_center, div_le_iff₀ hy]
        simpa only [sq] using mul_le_mul_of_nonneg_left y.property hR.le⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact continuous_const.inversion continuous_const continuous_subtype_val (fun x ↦ x.property.1)
  have hG : Continuous G := by
    apply Continuous.subtype_mk
    exact continuous_const.inversion continuous_const continuous_subtype_val
      (fun y ↦ dist_pos.mp (hR.trans_le y.property))
  exact ⟨⟨F, G, fun x ↦ Subtype.ext (inversion_inversion c hR.ne' x.val),
    fun y ↦ Subtype.ext (inversion_inversion c hR.ne' y.val)⟩, hF, hG⟩

theorem puncturedBallExterior_boundary (c : E) {R : ℝ} (hR : 0 < R)
    (x : {x : E // x ≠ c ∧ dist x c ≤ R}) (hx : dist x.val c = R) :
    (puncturedBallExterior c hR x).val = x.val :=
  inversion_of_mem_sphere hx

section Chart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace E S]

lemma openInclusionLocal (U : TopologicalSpace.Opens S) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : U → S) := by
  intro x
  let v := U.openPartialHomeomorphSubtypeCoe ⟨x⟩
  let d : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) U S ∞ :=
    { toPartialEquiv := v.toPartialEquiv
      open_source := v.open_source
      open_target := v.open_target
      contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
      contMDiffOn_invFun := by
        intro y hy
        apply (ContMDiffWithinAt.subtypeVal_comp_iff U (v.symm : S → U) _ y).mp
        exact contMDiffWithinAt_id.congr (fun z hz ↦ v.right_inv hz) (v.right_inv hy) }
  exact ⟨d, Set.mem_univ _, fun _ _ ↦ rfl⟩

variable [T1Space S]

/-- On the punctured source of a partial smooth chart taking the puncture to zero,
unit inversion gives a smooth local coordinate for the end. -/
theorem inversion_in_partial_chart
    (φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) S E ∞) (_h0 : 0 ∈ φ.target)
    (x : (⟨({φ.invFun 0} : Set S)ᶜ, isClosed_singleton.isOpen_compl⟩ :
      TopologicalSpace.Opens S)) (hx : x.val ∈ φ.source) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (fun y : (⟨({φ.invFun 0} : Set S)ᶜ, isClosed_singleton.isOpen_compl⟩ :
        TopologicalSpace.Opens S) ↦ inversion (0 : E) 1 (φ y.val)) x := by
  let U : TopologicalSpace.Opens S := ⟨({φ.invFun 0} : Set S)ᶜ, isClosed_singleton.isOpen_compl⟩
  have hφ := φ.isLocalDiffeomorphAt _ _ _ hx
  have hn : φ x.val ≠ 0 := by
    intro he
    apply x.property
    exact (φ.left_inv hx).symm.trans (congrArg φ.invFun he)
  exact ((openInclusionLocal (E := E) U x).comp (K := 𝓘(ℝ, E)) (P := E) hφ).comp
    (K := 𝓘(ℝ, E)) (P := E) (inversionLocal 0 zero_lt_one hn)

end Chart
end ExoticTorus.InvertedEnd
end
end

/- The punctured coordinate ball and its boundary -/
section
open scoped Manifold ContDiff Topology
open Set Metric Function TopologicalSpace EuclideanGeometry
noncomputable section

namespace ExoticTorus.Source

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev Disk := closedBall (0 : E4) 1
abbrev Ext := (fun y : E4 => ‖y‖) ⁻¹' Set.Ici (1 : ℝ)

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace E4 S]
abbrev Coordinate (S : Type*) [TopologicalSpace S] [ChartedSpace E4 S] :=
  PartialDiffeomorph (𝓡 4) (𝓡 4) S E4 ∞

abbrev core (φ : Coordinate S) : Set S := (φ.invFun '' ball 0 1)ᶜ
abbrev disk (φ : Coordinate S) : Set S := φ.invFun '' closedBall 0 1
abbrev puncture (φ : Coordinate S) : Opens S :=
  ⟨({φ.invFun 0} : Set S)ᶜ, isClosed_singleton.isOpen_compl⟩
abbrev cap (φ : Coordinate S) : Set (puncture φ) := Subtype.val ⁻¹' disk φ
abbrev inside (φ : Coordinate S) : Set (puncture φ) := Subtype.val ⁻¹' core φ

omit [T2Space S] in
lemma core_avoid_center (φ : Coordinate S) {x : S} (hx : x ∈ core φ) : x ≠ φ.invFun 0 :=
  fun h => hx ⟨0, mem_ball_self (by norm_num), h.symm⟩

lemma disk_closed (φ : Coordinate S) (hc : Disk ⊆ φ.target) : IsClosed (disk φ) :=
  ((isCompact_closedBall (0:E4) 1).image_of_continuousOn (φ.contMDiffOn_invFun.continuousOn.mono hc)).isClosed

omit [T2Space S] in
lemma core_closed (φ : Coordinate S) (hc : Disk ⊆ φ.target) : IsClosed (core φ) :=
  (φ.toOpenPartialHomeomorph.symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans hc)).isClosed_compl

omit [T2Space S] in
lemma xy_source (φ : Coordinate S) (hc : Disk ⊆ φ.target) {x : S} (hx : x ∈ disk φ) :
    x ∈ φ.source := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact φ.map_target (hc hy)

omit [T2Space S] in
lemma xy_coords (φ : Coordinate S) (hc : Disk ⊆ φ.target) {x : S} (hx : x ∈ disk φ) :
    dist (φ x) 0 ≤ 1 := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact (congrArg (fun z : E4 => dist z 0) (φ.right_inv (hc hy))).le.trans hy

lemma coord_ne (φ : Coordinate S) {x : puncture φ} (hx : (x:S) ∈ φ.source) : φ x ≠ 0 := by
  intro h
  apply x.property
  change (x : S) = φ.invFun 0
  exact (φ.left_inv hx).symm.trans (congrArg φ.invFun h)

def capCoordinates (φ : Coordinate S) (hc : Disk ⊆ φ.target) :
    cap φ ≃ₜ {y : E4 // y ≠ 0 ∧ dist y 0 ≤ 1} where
  toFun x := ⟨φ x.val.val, coord_ne φ (xy_source φ hc x.property), xy_coords φ hc x.property⟩
  invFun y := by
    have hy : y.val ∈ φ.target := hc y.property.2
    have hz : (0:E4) ∈ φ.target := hc (mem_closedBall_self (by norm_num))
    refine ⟨⟨φ.invFun y.val, ?_⟩, ⟨y.val,y.property.2,rfl⟩⟩
    intro h
    apply y.property.1
    exact (φ.right_inv hy).symm.trans ((congrArg φ h).trans (φ.right_inv hz))
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact φ.left_inv (xy_source φ hc x.property)
  right_inv y := Subtype.ext (φ.right_inv (hc y.property.2))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact φ.contMDiffOn_toFun.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x => xy_source φ hc x.property)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact φ.contMDiffOn_invFun.continuousOn.comp_continuous continuous_subtype_val (fun y : {y : E4 // y ≠ 0 ∧ dist y 0 ≤ 1} => hc y.property.2)

def outerCoordinates (φ : Coordinate S) (hc : Disk ⊆ φ.target) : cap φ ≃ₜ Ext :=
  (capCoordinates φ hc).trans ((ExoticTorus.InvertedEnd.puncturedBallExterior (0:E4) (R:=1) (by norm_num)).trans
    (Homeomorph.setCongr (by ext y; change (1 ≤ dist y 0) ↔ 1 ≤ ‖y‖; rw [dist_zero_right])))

lemma outer_eq (φ : Coordinate S) (hc : Disk ⊆ φ.target) (b : cap φ) :
    (outerCoordinates φ hc b : E4) = inversion 0 1 (φ b.val.val) := rfl

lemma outer_seam (φ : Coordinate S) (hc : Disk ⊆ φ.target) (b : cap φ) :
    (b : puncture φ) ∈ inside φ ↔ ‖(outerCoordinates φ hc b : E4)‖ = 1 := by
  let x := b.val.val
  have hx : x ∈ φ.source := xy_source φ hc b.property
  have hle : dist (φ x) 0 ≤ 1 := xy_coords φ hc b.property
  have hn : dist (φ x) 0 ≠ 0 := dist_ne_zero.mpr (coord_ne φ hx)
  have hcomp : x ∈ core φ ↔ dist (φ x) 0 = 1 := by
    constructor
    · intro h
      apply le_antisymm hle
      by_contra! hlt
      exact h ⟨φ x,hlt,φ.left_inv hx⟩
    · intro h
      rintro ⟨y, hy, heq⟩
      have hyφ : y ∈ φ.target := hc (ball_subset_closedBall hy)
      have hyx : φ x = y := heq ▸ φ.right_inv hyφ
      rw [hyx] at h
      exact (ne_of_lt hy) h
  rw [outer_eq, ← dist_zero_right, dist_inversion_center]
  change x ∈ core φ ↔ 1 ^ 2 / dist (φ x) 0 = 1
  rw [hcomp, div_eq_iff hn]
  norm_num [eq_comm]

def innerView (φ : Coordinate S) : inside φ ≃ₜ core φ :=
  (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : puncture φ → S)).homeomorphOfSubsetRange
    (fun x hx => ⟨⟨x, core_avoid_center φ hx⟩,rfl⟩)

end ExoticTorus.Source
end
end

/- From the coordinate-ball complement to the exact four-torus conclusion -/
section
open scoped Manifold ContDiff Topology
open Set Metric EuclideanGeometry

namespace ExoticTorus.Source

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace E4 S] [IsManifold (𝓡 4) ∞ S]
variable (φ : Coordinate S) (hc : Disk ⊆ φ.target)
variable (toDisk : core φ ≃ₜ Disk)
variable (boundary : ∀ a : core φ, (a : S) ∈ disk φ ↔ ‖(toDisk a : E4)‖ = 1)
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
variable {I : ModelWithCorners ℝ V H} [ChartedSpace H (core φ)]
variable (smoothInclusion : CompactCoreTransfer.SmoothEmbeddingInto (I := I) (Subtype.val : core φ → S))
variable (obstruction : ¬ ∃ f : core φ → CompactCoreTransfer.StdSphere,
  CompactCoreTransfer.SmoothEmbeddingInto (I := I) f)

include hc toDisk boundary smoothInclusion obstruction in
/-- Remove the center of the coordinate disk. Identifying the core with a disk and the punctured
cap with its inverted exterior gives a Euclidean parametrization smooth off the compact core. -/
theorem standardEnd_of_coordinate_core : ExoticTorus.PatchGlue.ObstructedStandardEnd := by
  let inn := (innerView φ).trans toDisk
  let out := outerCoordinates φ hc
  have compact : IsCompact (inside φ) := isCompact_iff_compactSpace.mpr inn.symm.compactSpace
  have closed : IsClosed (cap φ) := (disk_closed φ hc).preimage continuous_subtype_val
  have offCore {x : puncture φ} (hx : x ∉ inside φ) : x.val ∈ disk φ := by
    have ho : x.val ∈ φ.invFun '' ball 0 1 := Classical.not_not.mp hx
    exact image_mono ball_subset_closedBall ho
  have cover (x : puncture φ) : x ∈ inside φ ∨ x ∈ cap φ := by
    by_cases h : x ∈ inside φ
    · exact .inl h
    · exact .inr (offCore h)
  let F (x : puncture φ) := inversion (0 : E4) 1 (φ x.val)
  have seam (a : inside φ) : (a : puncture φ) ∈ cap φ ↔ ‖(inn a : E4)‖ = 1 :=
    boundary (innerView φ a)
  have regular (x : puncture φ) (hx : x ∉ inside φ) :
      IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ F x :=
    InvertedEnd.inversion_in_partial_chart φ (hc (mem_closedBall_self zero_le_one)) x
      (xy_source φ hc (offCore hx))
  obtain ⟨e, _, he⟩ := ClosedPasting.standard_end_pasting compact closed cover inn out seam
    (outer_seam φ hc) F (fun b => (outer_eq φ hc b).symm) regular
  refine ⟨puncture φ, inferInstance, inferInstance, inferInstance, ⟨e, inside φ, compact, he⟩, ?_⟩
  exact CompactCoreTransfer.obstruction_of_core_in_open smoothInclusion (puncture φ)
    (fun a => core_avoid_center φ a.property) obstruction

include hc toDisk boundary smoothInclusion obstruction in
/-- The nonembeddability of the coordinate-ball complement in the standard four-sphere
implies the exact affirmative existential statement of Open math problem mo-133797. -/
theorem exotic_four_torus_of_coordinate_core : OMA.S_mo_133797.ExoticFourTorus :=
  OMA.R_mo_133797_R1.main
    (PatchGlue.torus_of_obstructed_standard_end
      (standardEnd_of_coordinate_core φ hc toDisk boundary smoothInclusion obstruction))
    OMA.coveringStep

end ExoticTorus.Source
end

/- The four-ball premise and the conclusion -/
section
open scoped Manifold ContDiff Topology

namespace ExoticTorus.Source

/-- The coordinate-ball formulation of the geometric input to the four-torus construction.
The compact complement has its own smooth four-manifold-with-boundary atlas. The homeomorphism
of this complement with a disk takes exactly the common boundary to the unit sphere. -/
def CoordinateBallNonembedding : Prop :=
  ∃ (S : Type) (top : TopologicalSpace S),
    letI := top
    ∃ (_ : T2Space S) (charts : ChartedSpace E4 S),
      letI := charts
      IsManifold (𝓡 4) ∞ S ∧ Nonempty (S ≃ₜ CompactCoreTransfer.StdSphere) ∧
      ∃ φ : Coordinate S, Disk ⊆ φ.target ∧
        ∃ coreCharts : ChartedSpace (EuclideanHalfSpace 4) (core φ),
          letI := coreCharts
          IsManifold (𝓡∂ 4) ∞ (core φ) ∧
          (∃ h : core φ ≃ₜ Disk, ∀ a : core φ,
            (a : S) ∈ disk φ ↔ ‖(h a : E4)‖ = 1) ∧
          CompactCoreTransfer.SmoothEmbeddingInto (I := 𝓡∂ 4) (Subtype.val : core φ → S) ∧
          ¬ ∃ f : core φ → CompactCoreTransfer.StdSphere,
            CompactCoreTransfer.SmoothEmbeddingInto (I := 𝓡∂ 4) f

/-- The source proposition has precisely the geometric data used by the construction,
while the conclusion is the exact existential statement of problem mo-133797. -/
theorem exotic_four_torus_of_coordinate_ball_nonembedding (h : CoordinateBallNonembedding) :
    OMA.S_mo_133797.ExoticFourTorus := by
  obtain ⟨S, top, hausdorff, charts, ambientSmooth, _, φ, hc,
    coreCharts, _, ⟨toDisk, boundary⟩, smoothInclusion, obstruction⟩ := h
  let _ := top
  let _ := hausdorff
  let _ := charts
  let _ := ambientSmooth
  let _ := coreCharts
  exact exotic_four_torus_of_coordinate_core φ hc toDisk boundary smoothInclusion obstruction

end ExoticTorus.Source
end

#print axioms ExoticTorus.Source.exotic_four_torus_of_coordinate_ball_nonembedding

end FourTorusConstruction
