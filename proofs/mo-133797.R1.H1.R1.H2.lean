import OMAReductions.R_mo_133797_R1_H1_R1
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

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

open OMA.S_mo_133797 ExoticTorus.PatchGlue
open OMA.R_mo_133797_R1_H1_R1

theorem OMA.solution : OMA.R_mo_133797_R1_H1_R1.H2 := by
  intro B bt bc smooth h C compact regular
  have hb : Nonempty B := ⟨h.symm 0⟩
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
  exact ⟨c, hM, i, hi.injective, fi⟩
