import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-!
# The normalized one-color sign algebra of §13.1

In the cohomological free basis 1,u with u²=1, the plus idempotent is
(1+u)/2 and its inverse coefficient map doubles the constant coefficient.
The coefficient ring only needs to be commutative with 2 invertible.
-/

namespace OneColorSigns

variable {R : Type*} [CommRing R]

abbrev SignRing (R : Type*) [CommRing R] := QuadraticAlgebra R 1 0

def u : SignRing R := ⟨0, 1⟩

def plus (half : R) : SignRing R := ⟨half, half⟩

def minus (half : R) : SignRing R := ⟨half, -half⟩

/-- Evaluation at +1 and -1 identifies the rank-two algebra with the product
of the two sign sectors. The inverse is the two-point Fourier transform. -/
def coordinates (half : R) (hh : half + half = 1) : SignRing R ≃+* R × R where
  toFun z := (z.re + z.im, z.re - z.im)
  invFun p := ⟨half * (p.1 + p.2), half * (p.1 - p.2)⟩
  left_inv z := by
    apply QuadraticAlgebra.ext
    · dsimp
      linear_combination z.re * hh
    · dsimp
      linear_combination z.im * hh
  right_inv z := by
    obtain ⟨a,b⟩ := z
    apply Prod.ext
    · dsimp
      linear_combination a * hh
    · dsimp
      linear_combination b * hh
  map_add' x y := by apply Prod.ext <;> simp <;> ring
  map_mul' x y := by apply Prod.ext <;> simp <;> ring

theorem plus_coordinates (half : R) (hh : half + half = 1) :
    coordinates half hh (plus half) = (1, 0) := by
  apply Prod.ext <;> simp [coordinates, plus, hh]

theorem minus_coordinates (half : R) (hh : half + half = 1) :
    coordinates half hh (minus half) = (0, 1) := by
  apply Prod.ext <;> simp [coordinates, minus, hh, sub_neg_eq_add]

/-- The left inverse to multiplication by the plus idempotent on constants.
It is defined on all coefficients, so this gives a split injection. -/
theorem double_constant_leftInverse (half : R) (hh : half + half = 1) :
    Function.LeftInverse (fun z : SignRing R => 2 * z.re)
      (fun a : R => a • plus half) := by
  intro a
  simp [plus]
  linear_combination a * hh

/-- On the full +1 eigenspace doubling the constant coefficient is also a
right inverse. Thus there is no additional scalar relation in this sector. -/
theorem plus_recovers_eigenvector (half : R) (hh : half + half = 1)
    (z : SignRing R) (hz : u * z = z) : (2 * z.re) • plus half = z := by
  have hs : z.im = z.re := by simpa [u] using congrArg QuadraticAlgebra.re hz
  apply QuadraticAlgebra.ext <;> simp [plus, hs] <;> linear_combination z.re * hh

end OneColorSigns

/-!
# Survival of length zero under a finite-support bar realization

The last filtration step of Theorem 13.1 in *Exotic four-spheres detected
by Khovanov homology*. The spaces A, B, C in consecutive degrees represent
degrees -2, -1, 0. The positive-length pieces are genuine quotient modules.
Exactness at degree -1 on those pieces lets us lower the length of any
primitive of a length-zero boundary.
-/

namespace BarLength

universe u

variable {R : Type*} [Ring R]
variable {A B C : Type u} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- The previous filtration stage viewed inside the stage of length n+1. -/
def previous (F : ℕ → Submodule R B) (n : ℕ) : Submodule R (F (n+1)) :=
  (F n).comap (F (n+1)).subtype

/-- Length n+1 modulo lengths at most n. -/
abbrev layer (F : ℕ → Submodule R B) (n : ℕ) :=
  (F (n+1)) ⧸ previous F n

/-- The differential on the associated graded module at positive length. -/
def layerMap (F : ℕ → Submodule R B) (G : ℕ → Submodule R C) (d : B →ₗ[R] C)
    (hd : ∀ n, F n ≤ (G n).comap d) (n : ℕ) : layer F n →ₗ[R] layer G n :=
  (previous F n).mapQ (previous G n)
    (d.restrict (fun _ hx => hd (n+1) hx)) (fun _ hx => hd n hx)

/-- If the top component of a primitive is a cycle, exactness of this layer
allows us to replace it by a lower-length primitive of the same boundary. -/
theorem lower_primitive
    (F : ℕ → Submodule R A) (G : ℕ → Submodule R B) (J : ℕ → Submodule R C)
    (d₂ : A →ₗ[R] B) (d₁ : B →ₗ[R] C) (square : ∀ a, d₁ (d₂ a) = 0)
    (h₂ : ∀ n, F n ≤ (G n).comap d₂) (h₁ : ∀ n, G n ≤ (J n).comap d₁)
    (n : ℕ) (hexact : LinearMap.ker (layerMap G J d₁ h₁ n) ≤
      LinearMap.range (layerMap F G d₂ h₂ n))
    (b : B) (hb : b ∈ G (n+1)) (hdb : d₁ b ∈ J n) :
    ∃ b' ∈ G n, d₁ b' = d₁ b := by
  let x : G (n+1) := ⟨b, hb⟩
  have hcycle : (previous G n).mkQ x ∈ LinearMap.ker (layerMap G J d₁ h₁ n) := by
    change Submodule.Quotient.mk (p := previous J n) (⟨d₁ b, h₁ (n+1) hb⟩ : J (n+1)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).2 hdb
  obtain ⟨z, hz⟩ := hexact hcycle
  obtain ⟨a, rfl⟩ := (previous F n).mkQ_surjective z
  have hmem : b - d₂ a ∈ G n := by
    exact (Submodule.Quotient.eq (previous G n)).1 hz.symm
  exact ⟨b - d₂ a, hmem, by simp [square]⟩

/-- Every global primitive of a length-zero boundary can be replaced by a
length-zero primitive. Exhaustivity in degree -1 is the finite word-length
support condition; no boundedness of the filtration as a whole is needed. -/
theorem primitive_at_length_zero
    (F : ℕ → Submodule R A) (G : ℕ → Submodule R B) (J : ℕ → Submodule R C)
    (mono : Monotone J) (finiteSupport : ∀ b, ∃ n, b ∈ G n)
    (d₂ : A →ₗ[R] B) (d₁ : B →ₗ[R] C) (square : ∀ a, d₁ (d₂ a) = 0)
    (h₂ : ∀ n, F n ≤ (G n).comap d₂) (h₁ : ∀ n, G n ≤ (J n).comap d₁)
    (hexact : ∀ n, LinearMap.ker (layerMap G J d₁ h₁ n) ≤
      LinearMap.range (layerMap F G d₂ h₂ n))
    (b : B) (hdb : d₁ b ∈ J 0) : ∃ b' ∈ G 0, d₁ b' = d₁ b := by
  obtain ⟨n, hn⟩ := finiteSupport b
  induction n generalizing b with
  | zero => exact ⟨b, hn, rfl⟩
  | succ n ih =>
    obtain ⟨v, hv, he⟩ := lower_primitive F G J d₂ d₁ square h₂ h₁ n
      (hexact n) b hn (mono (Nat.zero_le n) hdb)
    obtain ⟨w, hw, hwv⟩ := ih v (he.symm ▸ hdb) hv
    exact ⟨w, hw, hwv.trans he⟩

/-- Inclusion of length-zero representatives, modulo their length-zero
boundaries, into the quotient by all boundaries. In degree zero, cohomology
is the subspace represented by cycles in this quotient. -/
def lengthZeroCokernelMap (G : ℕ → Submodule R B) (J : ℕ → Submodule R C)
    (d₁ : B →ₗ[R] C) (h₁ : ∀ n, G n ≤ (J n).comap d₁) :
    (J 0 ⧸ LinearMap.range (d₁.restrict (fun _ hx => h₁ 0 hx))) →ₗ[R]
      (C ⧸ LinearMap.range d₁) :=
  (LinearMap.range (d₁.restrict (fun _ hx => h₁ 0 hx))).mapQ
    (LinearMap.range d₁) (J 0).subtype (by
      rintro _ ⟨b, rfl⟩
      exact ⟨(b : B), rfl⟩)

/-- The length-zero map is injective even on the quotient by boundaries
before restricting to cycles. Hence its restriction to degree-zero cohomology
is injective as used in the final upper path of Theorem 13.1. -/
theorem lengthZeroCokernelMap_injective
    (F : ℕ → Submodule R A) (G : ℕ → Submodule R B) (J : ℕ → Submodule R C)
    (mono : Monotone J) (finiteSupport : ∀ b, ∃ n, b ∈ G n)
    (d₂ : A →ₗ[R] B) (d₁ : B →ₗ[R] C) (square : ∀ a, d₁ (d₂ a) = 0)
    (h₂ : ∀ n, F n ≤ (G n).comap d₂) (h₁ : ∀ n, G n ≤ (J n).comap d₁)
    (hexact : ∀ n, LinearMap.ker (layerMap G J d₁ h₁ n) ≤
      LinearMap.range (layerMap F G d₂ h₂ n)) :
    Function.Injective (lengthZeroCokernelMap G J d₁ h₁) := by
  apply (injective_iff_map_eq_zero _).2
  intro q hq
  let d₀ := d₁.restrict (fun _ hx => h₁ 0 hx)
  obtain ⟨c, rfl⟩ := (LinearMap.range d₀).mkQ_surjective q
  change Submodule.Quotient.mk (p := LinearMap.range d₁) (c : C) = 0 at hq
  obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
  obtain ⟨b', hb', he⟩ := primitive_at_length_zero F G J mono finiteSupport
    d₂ d₁ square h₂ h₁ hexact b (hb.symm ▸ c.property)
  apply (Submodule.Quotient.mk_eq_zero _).2
  exact ⟨⟨b', hb'⟩, Subtype.ext (he.trans hb)⟩

end BarLength

/-! Exhaustivity and length-zero survival for an ordinary direct-sum bar. -/

namespace BarLength

open scoped DirectSum

universe u

variable {R : Type*} [Ring R]

/-- The n-skeleton of an uncompleted direct sum by word length. -/
def skeleton (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
    (n : ℕ) : Submodule R (⨁ i, V i) where
  carrier := {x | ∀ j, n < j → x j = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb j hj; simp [ha j hj, hb j hj]
  smul_mem' := by
    intro c x hx j hj
    change c • x j = 0
    simp [hx j hj]

theorem skeleton_mono (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)] :
    Monotone (skeleton (R := R) V) := by
  intro m n h x hx j hj
  exact hx j (h.trans_lt hj)

/-- Every individual chain has a finite maximal length, including when the
pieces and the space of all possible lengths are infinite-dimensional. -/
theorem skeleton_exhaustive (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
    (x : ⨁ i, V i) : ∃ n, x ∈ skeleton (R := R) V n := by
  classical
  refine ⟨x.support.sup id, ?_⟩
  intro j hj
  by_contra h
  have hmem : j ∈ x.support := DFinsupp.mem_support_iff.2 h
  exact hj.not_ge (Finset.le_sup (f := id) hmem)

/-- In the direct-sum realization, only the positive-length exactness input
and the differential identities remain to be checked on the given bar. -/
theorem directSum_lengthZero_injective
    (U V W : ℕ → Type u) [∀ n, AddCommGroup (U n)] [∀ n, Module R (U n)]
    [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
    [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)]
    (d₂ : (⨁ i, U i) →ₗ[R] (⨁ i, V i)) (d₁ : (⨁ i, V i) →ₗ[R] (⨁ i, W i))
    (square : ∀ a, d₁ (d₂ a) = 0)
    (h₂ : ∀ n, skeleton U n ≤ (skeleton V n).comap d₂)
    (h₁ : ∀ n, skeleton V n ≤ (skeleton W n).comap d₁)
    (hexact : ∀ n, LinearMap.ker (layerMap (skeleton V) (skeleton W) d₁ h₁ n) ≤
      LinearMap.range (layerMap (skeleton U) (skeleton V) d₂ h₂ n)) :
    Function.Injective (lengthZeroCokernelMap (skeleton V) (skeleton W) d₁ h₁) :=
  lengthZeroCokernelMap_injective (skeleton U) (skeleton V) (skeleton W)
    (skeleton_mono W) (skeleton_exhaustive V) d₂ d₁ square h₂ h₁ hexact

end BarLength

/-!
# Relative degree estimates for the normalized positive bar layers

In §13.2 the n-th layer is (M ⊗ D^{⊗n} ⊗ K)[n]. Here D is the relative
cofiber, which raises the lower cohomology bound by one. Tensoring with K
preserves that bound. The shift [n] reads the old cohomology in degree d+n.
This model is formulated in terms of cohomology, so negative *chain groups*
need not vanish. The derived functors and their verified relative estimates
must be supplied for the chosen coefficient algebra.
-/

namespace NormalizedBounds

open BarLength
open scoped DirectSum

universe u v

/-- H(X) is supported in degrees at least a. -/
def Lower {Obj : Type*} (H : Obj → ℤ → Type v) (X : Obj) (a : ℤ) : Prop :=
  ∀ d, d < a → Subsingleton (H X d)

/-- Tensoring with a relatively j-connective module raises lower bounds by j.
Testing at zero suffices in a graded setting where tensor commutes with shifts. -/
def RelativeBound {Obj : Type*} (H : Obj → ℤ → Type v) (T : Obj → Obj) (j : ℤ) : Prop :=
  ∀ X a, Lower H X a → Lower H (T X) (a+j)

/-- The paper tests a relative lower bound only on nonnegative objects.
Compatibility of tensor with shifts turns those tests into all lower bounds. -/
theorem relativeBound_of_nonnegative_tests {Obj : Type*} (H : Obj → ℤ → Type v)
    (T : Obj → Obj) (shift : ℤ → Obj → Obj) (j : ℤ)
    (shiftH : ∀ a X d, H (shift a X) d ≃ H X (d+a))
    (tensorShift : ∀ a X d, H (T (shift a X)) d ≃ H (T X) (d+a))
    (test : ∀ X, Lower H X 0 → Lower H (T X) j) : RelativeBound H T j := by
  intro X a low d hd
  have normalized : Lower H (shift a X) 0 := by
    intro e he
    have := low (e+a) (by omega)
    exact (shiftH a X e).injective.subsingleton
  have := test (shift a X) normalized (d-a) (by omega)
  simpa using (tensorShift a X (d-a)).symm.injective.subsingleton

/-- The n relative cofibers exactly pay for the downward n-shift. -/
theorem normalized_layer_nonnegative {Obj : Type*} (H : Obj → ℤ → Type v)
    (M : Obj) (tensorD tensorK : Obj → Obj) (hM : Lower H M 0)
    (hD : RelativeBound H tensorD 1) (hK : RelativeBound H tensorK 0)
    (n : ℕ) (d : ℤ) (hd : d < 0) :
    Subsingleton (H (tensorK (tensorD^[n] M)) (d+n)) := by
  have bound : ∀ j : ℕ, Lower H (tensorD^[j] M) j := by
    intro j
    induction j with
    | zero => simpa using hM
    | succ j ih =>
      simpa [Function.iterate_succ_apply'] using hD (tensorD^[j] M) j ih
  apply hK _ n (bound n)
  omega

variable {R : Type*} [Ring R]
variable {A B C : Type u} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- Cycles in the middle module modulo the boundaries lying in those cycles.
For a differential square zero this is exactly the module ker g / im f. -/
abbrev MiddleCohomology (f : A →ₗ[R] B) (g : B →ₗ[R] C) :=
  LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype

/-- Zero cohomology of a graded layer gives the exactness used in the
finite-length argument. No choice of chain contracting homotopies is needed. -/
theorem exact_of_zero_cohomology (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : Subsingleton (MiddleCohomology f g)) : LinearMap.ker g ≤ LinearMap.range f := by
  intro b hb
  let bd := (LinearMap.range f).comap (LinearMap.ker g).subtype
  have hz : bd.mkQ ⟨b, hb⟩ = 0 := h.elim _ _
  exact (Submodule.Quotient.mk_eq_zero bd).1 hz

/-- Length-zero survival for a direct-sum realization after identifying the
degree -1 cohomology of its length n+1 piece with that of the normalized
relative tensor. This replaces all positive-length exactness hypotheses
with the two relative estimates used in Theorem 13.1. -/
theorem lengthZero_injective_of_relative_bounds
    {Obj : Type*} (H : Obj → ℤ → Type v) (M : Obj) (tensorD tensorK : Obj → Obj)
    (hM : Lower H M 0) (hD : RelativeBound H tensorD 1) (hK : RelativeBound H tensorK 0)
    (U V W : ℕ → Type u) [∀ n, AddCommGroup (U n)] [∀ n, Module R (U n)]
    [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
    [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)]
    (d₂ : (⨁ i, U i) →ₗ[R] (⨁ i, V i)) (d₁ : (⨁ i, V i) →ₗ[R] (⨁ i, W i))
    (square : ∀ a, d₁ (d₂ a) = 0)
    (h₂ : ∀ n, skeleton U n ≤ (skeleton V n).comap d₂)
    (h₁ : ∀ n, skeleton V n ≤ (skeleton W n).comap d₁)
    (layerIdentification : ∀ n, MiddleCohomology
      (layerMap (skeleton U) (skeleton V) d₂ h₂ n)
      (layerMap (skeleton V) (skeleton W) d₁ h₁ n) ≃
      H (tensorK (tensorD^[n+1] M)) (-1+(n+1 : ℕ))) :
    Function.Injective (lengthZeroCokernelMap (skeleton V) (skeleton W) d₁ h₁) := by
  apply directSum_lengthZero_injective U V W d₂ d₁ square h₂ h₁
  intro n
  apply exact_of_zero_cohomology
  have := normalized_layer_nonnegative H M tensorD tensorK hM hD hK (n+1) (-1) (by decide)
  exact (layerIdentification n).injective.subsingleton

end NormalizedBounds

/-! Passing from the quotient by boundaries to actual degree-zero cohomology. -/

namespace BarLength

universe u

variable {R : Type*} [Ring R]
variable {A B C D : Type u} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module R D]

/-- The outgoing differential on the quotient by incoming boundaries. -/
def outgoing (f : A →ₗ[R] B) (g : B →ₗ[R] C) (sq : ∀ a, g (f a) = 0) :
    (B ⧸ LinearMap.range f) →ₗ[R] C :=
  (LinearMap.range f).liftQ g (by rintro _ ⟨a, rfl⟩; exact sq a)

/-- Degree-zero cohomology as the subspace of cosets represented by cycles. -/
abbrev Hzero (f : A →ₗ[R] B) (g : B →ₗ[R] C) (sq : ∀ a, g (f a) = 0) :=
  LinearMap.ker (outgoing f g sq)

def lengthZeroHzeroMap (G : ℕ → Submodule R B) (J : ℕ → Submodule R C)
    (d₁ : B →ₗ[R] C) (h₁ : ∀ n, G n ≤ (J n).comap d₁)
    (d₀ : C →ₗ[R] D) (sq : ∀ b, d₀ (d₁ b) = 0) :
    Hzero (d₁.restrict (fun _ hx => h₁ 0 hx)) (d₀.comp (J 0).subtype)
      (fun b => sq b) →ₗ[R] Hzero d₁ d₀ sq :=
  (lengthZeroCokernelMap G J d₁ h₁).restrict (by
    intro q hq
    obtain ⟨c, rfl⟩ := (LinearMap.range (d₁.restrict (fun _ hx => h₁ 0 hx))).mkQ_surjective q
    exact hq)

/-- The concrete cohomology map is a restriction of the previously checked
injection. Composing it with any independently injected length-zero seed
keeps that seed injective in the realization. -/
theorem lengthZeroHzeroMap_injective (G : ℕ → Submodule R B) (J : ℕ → Submodule R C)
    (d₁ : B →ₗ[R] C) (h₁ : ∀ n, G n ≤ (J n).comap d₁)
    (d₀ : C →ₗ[R] D) (sq : ∀ b, d₀ (d₁ b) = 0)
    (h : Function.Injective (lengthZeroCokernelMap G J d₁ h₁)) :
    Function.Injective (lengthZeroHzeroMap G J d₁ h₁ d₀ sq) := by
  intro x y he
  apply Subtype.ext
  apply h
  exact congrArg Subtype.val he

end BarLength
namespace BarLength

open NormalizedBounds
open scoped DirectSum

universe u v

variable {R : Type*} [Ring R]

/-- The scalar map through the nonnegative normalized bar is injective as soon
as the cap evaluation has been injected into its length-zero cohomology.
The latter input is the lower-path page calculation in §13.2; this theorem
establishes the subsequent passage through the upper-path bar. -/
theorem scalar_seed_survives
    {Obj : Type*} (H : Obj → ℤ → Type v) (M : Obj) (tensorD tensorK : Obj → Obj)
    (hM : Lower H M 0) (hD : RelativeBound H tensorD 1) (hK : RelativeBound H tensorK 0)
    (U V W : ℕ → Type u) [∀ n, AddCommGroup (U n)] [∀ n, Module R (U n)]
    [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
    [∀ n, AddCommGroup (W n)] [∀ n, Module R (W n)]
    (d₂ : (⨁ i, U i) →ₗ[R] (⨁ i, V i)) (d₁ : (⨁ i, V i) →ₗ[R] (⨁ i, W i))
    (sq₁ : ∀ a, d₁ (d₂ a) = 0)
    (h₂ : ∀ n, skeleton U n ≤ (skeleton V n).comap d₂)
    (h₁ : ∀ n, skeleton V n ≤ (skeleton W n).comap d₁)
    (layers : ∀ n, MiddleCohomology
      (layerMap (skeleton U) (skeleton V) d₂ h₂ n)
      (layerMap (skeleton V) (skeleton W) d₁ h₁ n) ≃
      H (tensorK (tensorD^[n+1] M)) (-1+(n+1 : ℕ)))
    {D P : Type u} [AddCommGroup D] [Module R D] [AddCommGroup P] [Module R P]
    (d₀ : (⨁ i, W i) →ₗ[R] D) (sq₀ : ∀ b, d₀ (d₁ b) = 0)
    (seed : P →ₗ[R] Hzero (d₁.restrict (fun _ hx => h₁ 0 hx))
      (d₀.comp (skeleton W 0).subtype) (fun b => sq₀ b))
    (capInjective : Function.Injective seed) :
    Function.Injective ((lengthZeroHzeroMap (skeleton V) (skeleton W) d₁ h₁ d₀ sq₀).comp seed) :=
  (lengthZeroHzeroMap_injective _ _ _ _ _ _ (lengthZero_injective_of_relative_bounds
    H M tensorD tensorK hM hD hK U V W d₂ d₁ sq₁ h₂ h₁ layers)).comp capInjective

end BarLength

#print axioms OneColorSigns.coordinates
#print axioms OneColorSigns.plus_coordinates
#print axioms OneColorSigns.minus_coordinates
#print axioms OneColorSigns.double_constant_leftInverse
#print axioms OneColorSigns.plus_recovers_eigenvector
#print axioms BarLength.lower_primitive
#print axioms BarLength.primitive_at_length_zero
#print axioms BarLength.lengthZeroCokernelMap_injective
#print axioms BarLength.skeleton_exhaustive
#print axioms BarLength.directSum_lengthZero_injective
#print axioms NormalizedBounds.relativeBound_of_nonnegative_tests
#print axioms NormalizedBounds.normalized_layer_nonnegative
#print axioms NormalizedBounds.exact_of_zero_cohomology
#print axioms NormalizedBounds.lengthZero_injective_of_relative_bounds
#print axioms BarLength.lengthZeroHzeroMap_injective
#print axioms BarLength.scalar_seed_survives
