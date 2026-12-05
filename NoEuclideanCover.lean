import EuclideanCovers

open Set Topology IsManifold Function Metric
open scoped Manifold ContDiff

namespace FourTorusConstruction.EuclideanCovers

open ExoticTorus.PatchGlue

universe u

/-- A surjective topological covering with smooth local inverse charts everywhere. -/
def HasStandardEuclideanCover {Y : Type u} [TopologicalSpace Y] (c : ChartedSpace E4 Y) : Prop :=
  letI := c
  ∃ p : E4 → Y, IsCoveringMap p ∧ Surjective p ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ p

/-- Insert the obstructed smooth patch into any chosen nonempty smooth four-manifold.
The resulting atlas lives on the same underlying topological space. -/
theorem no_euclidean_cover_of_standard_end {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [Nonempty Y] [old : ChartedSpace E4 Y] [IsManifold (𝓡 4) ∞ Y]
    (hyp : ObstructedStandardEnd) :
    ∃ c : ChartedSpace E4 Y, letI := c
      IsManifold (𝓡 4) ∞ Y ∧ ¬ HasStandardEuclideanCover c := by
  obtain ⟨B, bt, bc, smooth, ⟨h, C, compact, regular⟩, obstruction⟩ := hyp
  let _ := bt
  let _ := bc
  let _ := smooth
  have hb : Nonempty B := ⟨h.symm 0⟩
  have sc : SimplyConnectedSpace B := h.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨u, hu, hd⟩ := euclideanPatch (Classical.arbitrary Y)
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
  refine ⟨c, hM, ?_⟩
  rintro ⟨p, hp, onto, coverSmooth⟩
  exact obstruction (@liftPatch Y B _ bt c bc sc p hp onto coverSmooth i hi.injective fi)

/-- The four-ball nonembedding hypothesis provides a smoothing that has no smooth
surjective cover from ordinary Euclidean four-space. -/
theorem no_euclidean_cover_of_coordinate_ball {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [Nonempty Y] [old : ChartedSpace E4 Y] [IsManifold (𝓡 4) ∞ Y]
    (hyp : ExoticTorus.Source.CoordinateBallNonembedding) :
    ∃ c : ChartedSpace E4 Y, letI := c
      IsManifold (𝓡 4) ∞ Y ∧ ¬ HasStandardEuclideanCover c := by
  obtain ⟨S, top, hausdorff, charts, ambientSmooth, _, φ, hc,
    coreCharts, _, ⟨toDisk, boundary⟩, smoothInclusion, obstruction⟩ := hyp
  let _ := top
  let _ := hausdorff
  let _ := charts
  let _ := ambientSmooth
  let _ := coreCharts
  exact no_euclidean_cover_of_standard_end
    (ExoticTorus.Source.standardEnd_of_coordinate_core φ hc toDisk boundary smoothInclusion obstruction)

/-- For a connected base, apply an explicit Cartan–Hadamard implication for the chosen
notion of a complete nonpositively curved metric on each smoothing. -/
theorem no_complete_nonpositive_metric_of_coordinate_ball {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    [old : ChartedSpace E4 Y] [IsManifold (𝓡 4) ∞ Y]
    (hyp : ExoticTorus.Source.CoordinateBallNonembedding)
    (admitsCompleteNonpositiveMetric : ChartedSpace E4 Y → Prop)
    (cartanHadamard : ∀ c : ChartedSpace E4 Y, letI := c
      IsManifold (𝓡 4) ∞ Y → admitsCompleteNonpositiveMetric c → HasStandardEuclideanCover c) :
    ∃ c : ChartedSpace E4 Y, letI := c
      IsManifold (𝓡 4) ∞ Y ∧ ¬ HasStandardEuclideanCover c ∧ ¬ admitsCompleteNonpositiveMetric c := by
  obtain ⟨c, sm, obstruction⟩ := no_euclidean_cover_of_coordinate_ball (Y := Y) hyp
  exact ⟨c, sm, obstruction, fun g => obstruction (cartanHadamard c sm g)⟩

end FourTorusConstruction.EuclideanCovers

#print axioms FourTorusConstruction.EuclideanCovers.no_euclidean_cover_of_coordinate_ball
#print axioms FourTorusConstruction.EuclideanCovers.no_complete_nonpositive_metric_of_coordinate_ball
