import ExoticFourTorus
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set Topology IsManifold Function Metric
open scoped Manifold ContDiff ContinuousMap

namespace FourTorusConstruction.EuclideanCovers

open ExoticTorus.PatchGlue

/-- Compress all of Euclidean four-space into a smooth chart about a chosen point. -/
theorem euclideanPatch {Y : Type*} [TopologicalSpace Y] [ChartedSpace E4 Y]
    [IsManifold (𝓡 4) ∞ Y] (y : Y) :
    ∃ u : E4 → Y, Injective u ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ u := by
  let e := chartAt E4 y
  have hy := e.map_source (mem_chart_source E4 y)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp e.open_target (e y) hy
  let v := OpenPartialHomeomorph.univBall (e y) r
  have hs : v.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : v.target = ball (e y) r := OpenPartialHomeomorph.univBall_target _ hr
  let q : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 E4 ∞ :=
    { toPartialEquiv := v.toPartialEquiv
      open_source := v.open_source
      open_target := v.open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := ht ▸ OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn }
  let t := q.trans (chartDiff (chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) y)).symm
  have all (x : E4) : x ∈ t.source := by
    have hx : x ∈ v.source := hs ▸ mem_univ x
    exact ⟨hx, hb (ht ▸ v.map_source hx)⟩
  refine ⟨t, fun a b hab ↦ t.toPartialEquiv.injOn (all a) (all b) hab,
    fun x ↦ ⟨t, all x, fun _ _ ↦ rfl⟩⟩

/-- A simply connected patch embedded in the base of a smooth surjective covering lifts
as another smooth embedding. -/
theorem liftPatch {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    [ChartedSpace E4 Y] [ChartedSpace E4 B] [SimplyConnectedSpace B]
    {p : E4 → Y} (hp : IsCoveringMap p) (onto : Surjective p)
    (smooth : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p) {f : B → Y}
    (inj : Injective f) (hf : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f) :
    ∃ g : B → E4, Injective g ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g := by
  let : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace E4 B
  let b : B := Classical.arbitrary B
  obtain ⟨v, hv⟩ := onto (f b)
  let F : C(B, Y) := ⟨f, hf.contMDiff.continuous⟩
  obtain ⟨g, ⟨_, hg⟩, _⟩ := hp.existsUnique_continuousMap_lifts F b v hv
  have he : p ∘ g = f := hg
  exact ⟨g, (he ▸ inj : Injective (p ∘ g)).of_comp,
    localDiffeomorph_of_continuous_lift smooth hf g.continuous he⟩

universe u

/-- A distinct smooth manifold with the given underlying homeomorphism type. -/
def HasExoticPartner (Y : Type u) [TopologicalSpace Y] [ChartedSpace E4 Y] : Prop :=
  ∃ (X : Type u) (t : TopologicalSpace X), letI := t
    ∃ c : ChartedSpace E4 X, letI := c
      IsManifold (𝓡 4) ∞ X ∧ Nonempty (X ≃ₜ Y) ∧ ¬ Nonempty (Diffeomorph (𝓡 4) (𝓡 4) X Y ∞)


private theorem incompatible {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace E4 B] [ChartedSpace E4 X] [ChartedSpace E4 Y]
    [SimplyConnectedSpace B] {p : E4 → Y} (hp : IsCoveringMap p) (onto : Surjective p)
    (smooth : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p) {i : B → X} (inj : Injective i)
    (hi : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ i)
    (obstruction : ¬ ∃ g : B → E4, Injective g ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g) :
    ¬ Nonempty (Diffeomorph (𝓡 4) (𝓡 4) X Y ∞) := by
  rintro ⟨d⟩
  apply obstruction
  exact liftPatch hp onto smooth (d.injective.comp inj)
    (fun b ↦ IsLocalDiffeomorphAt.comp (K := 𝓡 4) (P := Y) (hi b) (d.isLocalDiffeomorph (i b)))

/-- Inserting a compactly supported exotic smoothing produces an exotic partner for a
Hausdorff smooth four-manifold covered smoothly by Euclidean four-space. -/
theorem partner_of_standard_end {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [old : ChartedSpace E4 Y] [IsManifold (𝓡 4) ∞ Y] {p : E4 → Y}
    (hp : IsCoveringMap p) (onto : Surjective p)
    (coverSmooth : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p)
    (hyp : ObstructedStandardEnd) : HasExoticPartner Y := by
  obtain ⟨B, bt, bc, smooth, ⟨h, C, compact, regular⟩, obstruction⟩ := hyp
  let _ := bt
  let _ := bc
  let _ := smooth
  have hb : Nonempty B := ⟨h.symm 0⟩
  have sc : SimplyConnectedSpace B := h.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨u, hu, hd⟩ := euclideanPatch (p 0)
  let i : B → Y := u ∘ h
  have hi : IsOpenEmbedding i := (hd.isLocalHomeomorph.isOpenEmbedding_of_injective hu).comp
    h.isOpenEmbedding
  let W : TopologicalSpace.Opens Y :=
    ⟨(i '' C)ᶜ, (compact.image hi.continuous).isClosed.isOpen_compl⟩
  have hW : Nonempty W := by
    obtain ⟨z, hz⟩ := Set.nonempty_compl.mpr (compact.image h.continuous).ne_univ
    refine ⟨⟨i (h.symm z), ?_⟩⟩
    rintro ⟨b, hbC, heq⟩
    apply hz
    exact ⟨b, hbC, (congrArg h (hi.injective heq)).trans (h.apply_symm_apply z)⟩
  have hj : IsOpenEmbedding (Subtype.val : W → Y) := W.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨s, hs⟩ := collarTransition hi W hW (J := (𝓡 4)) (I := 𝓡 4) (by
    intro b hw
    have h1 := regular b (fun hbC ↦ hw ⟨b, hbC, rfl⟩)
    exact h1.comp (K := (𝓡 4)) (P := Y) (hd (h b)))
  let P (b : B) := chartDiff (chart_mem_maximalAtlas (I := 𝓡 4) (n := ∞) b)
  let Q (w : W) := chartDiff (chart_mem_maximalAtlas (I := (𝓡 4)) (n := ∞) w)
  have hP (b : B) : b ∈ (P b).source := mem_chart_source _ _
  have hQ (w : W) : w ∈ (Q w).source := mem_chart_source _ _
  have covered (x : Y) : x ∈ range i ∪ range (Subtype.val : W → Y) := by
    by_cases hx : x ∈ i '' C
    · obtain ⟨b, _, rfl⟩ := hx
      exact Or.inl ⟨b, rfl⟩
    · exact Or.inr ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨c, hM, fi, _⟩ := glue hi hj covered P hP Q hQ s hs
  refine ⟨Y, inferInstance, c, hM, ⟨Homeomorph.refl _⟩, ?_⟩
  exact @incompatible B Y Y bt _ _ bc c old sc p hp onto coverSmooth i hi.injective fi obstruction

/-- The four-ball obstruction in OpenAI's Khovanov manuscript suffices for every
Hausdorff smooth four-manifold admitting a smooth covering by Euclidean four-space. -/
theorem partner_of_coordinate_ball_nonembedding {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [old : ChartedSpace E4 Y] [IsManifold (𝓡 4) ∞ Y] {p : E4 → Y}
    (hp : IsCoveringMap p) (onto : Surjective p)
    (coverSmooth : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p)
    (h : ExoticTorus.Source.CoordinateBallNonembedding) : HasExoticPartner Y := by
  obtain ⟨S, top, hausdorff, charts, ambientSmooth, _, φ, hc,
    coreCharts, _, ⟨toDisk, boundary⟩, smoothInclusion, obstruction⟩ := h
  let _ := top
  let _ := hausdorff
  let _ := charts
  let _ := ambientSmooth
  let _ := coreCharts
  exact partner_of_standard_end hp onto coverSmooth
    (ExoticTorus.Source.standardEnd_of_coordinate_core φ hc toDisk boundary smoothInclusion obstruction)

end FourTorusConstruction.EuclideanCovers
