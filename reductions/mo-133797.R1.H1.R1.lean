import OMAReductions.R_mo_133797_R1
import Mathlib.Analysis.Convex.Contractible

open OMA.S_mo_133797
open scoped Manifold ContDiff

namespace OMA.R_mo_133797_R1_H1_R1
/-- A smoothing of topological Euclidean four-space with a standard end, containing a smooth
obstruction to embedding the whole open manifold into ordinary Euclidean four-space. -/
def H1 : Prop :=
  ∃ (B : Type) (bt : TopologicalSpace B),
    letI := bt
    ∃ bc : ChartedSpace (EuclideanSpace ℝ (Fin 4)) B, letI := bc
      IsManifold (𝓡 4) ∞ B ∧
      (∃ (h : B ≃ₜ (EuclideanSpace ℝ (Fin 4))) (C : Set B), IsCompact C ∧
        ∀ b, b ∉ C → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ h b) ∧
      ¬ ∃ g : B → (EuclideanSpace ℝ (Fin 4)), Function.Injective g ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g


/-- An arbitrary four-dimensional smoothing standard outside a compact set fits as a smooth
open patch in a smooth structure on the underlying topological four-torus. -/
def H2 : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) B],
    IsManifold (𝓡 4) ∞ B → ∀ (h : B ≃ₜ (EuclideanSpace ℝ (Fin 4))) (C : Set B), IsCompact C →
    (∀ b, b ∉ C → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ h b) →
    ∃ c : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (ModelProd (EuclideanSpace ℝ (Fin 1))
          (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))) Torus4, letI := c
      IsManifold TorusModel ∞ Torus4 ∧
        ∃ i : B → Torus4, Function.Injective i ∧ IsLocalDiffeomorph (𝓡 4) TorusModel ∞ i

theorem main : H1 → H2 → OMA.R_mo_133797_R1.H1 := by
  intro h1 h2
  obtain ⟨B, bt, bc, smooth, ⟨h, C, compact, regular⟩, obstruction⟩ := h1
  let _ := bt
  let _ := bc
  have sc : SimplyConnectedSpace B := h.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨c, hM, hi⟩ := h2 B smooth h C compact regular
  exact ⟨B, bt, bc, Torus4, inferInstance, c, hM, ⟨Homeomorph.refl _⟩, smooth, sc, hi, obstruction⟩

end OMA.R_mo_133797_R1_H1_R1
