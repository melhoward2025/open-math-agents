import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import SatelliteCharacters
import TwoSurfaceTest

/-! # Representations of the two satellite knot bars and the free handle

Both marked meridians are actual amalgamation relators. The three peripheral
trace readings match with a transcendental squared polygon-zero trace.
The final theorem specializes both satellite groups to the primes 5 and 11. -/

section

open Matrix
open scoped MatrixGroups Monoid.Coprod

namespace Satellite.KnotBar
variable {P G : Type*} [Group P] [Group G]

abbrev Pair := FreeGroup (Fin 2)
def first : Pair := FreeGroup.of 0
def second : Pair := FreeGroup.of 1

/-- Adjoin a marked free pair to the satellite, identifying its product with the meridian. -/
def meridianRel (μ : P) : Set (P ∗ Pair) :=
  {Monoid.Coprod.inl μ * (Monoid.Coprod.inr (first*second))⁻¹}

abbrev Bar (μ : P) := (P ∗ Pair) ⧸ Subgroup.normalClosure (meridianRel μ)

def knot (μ : P) : P →* Bar μ := (QuotientGroup.mk' _).comp Monoid.Coprod.inl
def pair (μ : P) : Pair →* Bar μ := (QuotientGroup.mk' _).comp Monoid.Coprod.inr

/-- The boundary word whose trace occurs in the conic constraints. -/
def readingWord (μ lng : P) : Bar μ :=
  pair μ first * knot μ lng * (pair μ first)⁻¹ * (knot μ lng)⁻¹

theorem knot_meridian (μ : P) : knot μ μ = pair μ first * pair μ second := by
  rw [← map_mul]
  apply mul_inv_eq_one.mp
  change (QuotientGroup.mk' _) _ * ((QuotientGroup.mk' _) _)⁻¹ = _
  rw [← map_inv, ← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.subset_normalClosure (Set.mem_singleton _)

def glue (μ : P) (ρ : P →* G) (β : Pair →* G) (h : ρ μ = β (first*second)) :
    Bar μ →* G :=
  QuotientGroup.lift _ (Monoid.Coprod.lift ρ β) (Subgroup.normalClosure_le_normal (by
    rintro g (rfl : g = _)
    simp [MonoidHom.mem_ker, h]))

@[simp] theorem glue_knot (μ : P) (ρ : P →* G) (β : Pair →* G) (h) (g : P) :
    glue μ ρ β h (knot μ g) = ρ g := rfl

@[simp] theorem glue_pair (μ : P) (ρ : P →* G) (β : Pair →* G) (h) (g : Pair) :
    glue μ ρ β h (pair μ g) = β g := rfl

/-- The bar readings come from a single representation of the actual amalgam. -/
def reading {K : Type*} [Field K] (μ lng : P) (ρ : P →* SL(2,K)) (x y t : K) : Prop :=
  ∃ Φ : Bar μ →* SL(2,K), Φ.comp (knot μ) = ρ ∧
    (Φ (pair μ first)).1.trace = x ∧ (Φ (pair μ second)).1.trace = y ∧
    (Φ (readingWord μ lng)).1.trace = t

private lemma inv_coe {K : Type*} [Field K] (A : SL(2,K)) :
    A⁻¹.1 = A.1⁻¹ := by
  rw [SpecialLinearGroup.coe_inv, Matrix.inv_def, A.property, Ring.inverse_one, one_smul]

theorem reading_of_peripheral {K : Type*} [Field K] {q l x y t : K}
    (μ lng : P) (ρ : P →* SL(2,K))
    (hm : (ρ μ).1 = MatchedTrace.diagSL q) (hl : (ρ lng).1 = MatchedTrace.diagSL l)
    (h : MatchedTrace.peripheral_reading q l x y t) : reading μ lng ρ x y t := by
  obtain ⟨A,B,hA,hB,hAB,ha,hb,ht⟩ := h
  let a : SL(2,K) := ⟨A,hA⟩
  let b : SL(2,K) := ⟨B,hB⟩
  let β : Pair →* SL(2,K) := FreeGroup.lift ![a,b]
  have ba : β first = a := by simp [β,first]
  have bb : β second = b := by simp [β,second]
  have seam : ρ μ = β (first*second) := by
    rw [map_mul,ba,bb]
    exact Subtype.ext (hm.trans hAB.symm)
  refine ⟨glue μ ρ β seam,rfl,?_,?_,?_⟩
  · simpa only [glue_pair,ba] using ha
  · simpa only [glue_pair,bb] using hb
  · simp only [readingWord,map_mul,map_inv,glue_pair,glue_knot,ba,
      SpecialLinearGroup.coe_mul,inv_coe,hl]
    exact ht
end Satellite.KnotBar

end

section

open Matrix Polynomial
open scoped MatrixGroups
namespace Satellite.KnotBar

variable {P P' k L : Type*} [Group P] [Group P'] [Field k] [Field L] [Algebra k L]

/-- Apply the coefficient embedding entrywise to a special-linear representation. -/
def baseChange (ρ : P →* SL(2,k)) : P →* SL(2,L) :=
  (SpecialLinearGroup.map (algebraMap k L)).comp ρ

theorem baseChange_trace (ρ : P →* SL(2,k)) (g : P) :
    ((baseChange (L := L) ρ) g).1.trace = algebraMap k L (ρ g).1.trace := by
  simp [baseChange,Matrix.trace_fin_two]

private theorem baseChange_diag (ρ : P →* SL(2,k)) (g : P) (q : k)
    (h : (ρ g).1 = MatchedTrace.diagSL q) :
    ((baseChange (L := L) ρ) g).1 = MatchedTrace.diagSL (algebraMap k L q) := by
  change (algebraMap k L).mapMatrix (ρ g).1 = _
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MatchedTrace.diagSL]

/-- The group representation of the remaining free handle, including the discriminant sheet. -/
def handleReading (X x Y Z : L) : Prop :=
  ∃ ρ : Pair →* SL(2,L),
    (ρ first).1.trace = X ∧ (ρ second).1.trace = x ∧
    (ρ (first*second)).1.trace = (X*x+Z)/2 ∧
    (ρ (first*second*first⁻¹*second⁻¹)).1.trace = Y

/-- Both knot bars in the matched trace family lift to representations of the
meridian amalgams with the specified knot groups. The whole knot restriction is
retained under scalar extension, including any chosen companion trace. -/
theorem matched_bars [CharZero k] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L]
    [IsAlgClosed L] (μ lng : P) (μ' lng' : P') (ρ : P →* SL(2,k)) (ρ' : P' →* SL(2,k))
    (q l Q l' : k)
    (hμ : (ρ μ).1 = MatchedTrace.diagSL q) (hlng : (ρ lng).1 = MatchedTrace.diagSL l)
    (hμ' : (ρ' μ').1 = MatchedTrace.diagSL Q) (hlng' : (ρ' lng').1 = MatchedTrace.diagSL l')
    (hq : q-q⁻¹ ≠ 0) (hl : l-l⁻¹ ≠ 0) (hQ : Q-Q⁻¹ ≠ 0) (hl' : l'-l'⁻¹ ≠ 0)
    (U : L) (hU : U ≠ 0) :
    ∃ x y X Y Z : L,
      reading μ lng (baseChange (L := L) ρ) x y x ∧
      reading μ' lng' (baseChange (L := L) ρ') X Y y ∧ handleReading X x Y Z ∧
      X-(algebraMap k L) Q*Y=U ∧ Function.Injective (aeval (x^2) : k[X] →ₐ[k] L) := by
  obtain ⟨x,y,X,Y,Z,bar,bar',handle,matchU,detect⟩ :=
    MatchedTrace.three_bar_detection q l Q l' hq hl hQ hl' U hU
  exact ⟨x,y,X,Y,Z,reading_of_peripheral _ _ _ (baseChange_diag ρ μ q hμ)
    (baseChange_diag ρ lng l hlng) bar,
    reading_of_peripheral _ _ _ (baseChange_diag ρ' μ' Q hμ')
      (baseChange_diag ρ' lng' l' hlng') bar',handle,matchU,detect⟩

end Satellite.KnotBar

end

section

open Matrix
open scoped MatrixGroups
namespace Satellite.Crossing

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- A normalized, active knot character provides fixed peripheral matrices for the bars. -/
structure PinnedCharacter (p : ℕ) (k : Type*) [Field k] where
  rep : SatelliteGroup p →* SL(2,k)
  eigenMeridian : k
  eigenLongitude : k
  axisRoot : k
  primitive : IsPrimitiveRoot axisRoot (2*p)
  active : (rep (Splice.companion p j w (TorusKnot.r p))).1.trace=axisRoot+axisRoot⁻¹
  meridian : (rep (satelliteU p)).1=MatchedTrace.diagSL eigenMeridian
  longitude : (rep (satelliteLongitude p)).1=MatchedTrace.diagSL eigenLongitude
  meridian_gap : eigenMeridian-eigenMeridian⁻¹ ≠ 0
  longitude_gap : eigenLongitude-eigenLongitude⁻¹ ≠ 0
  slope : ((eigenLongitude-eigenLongitude⁻¹)/(eigenMeridian-eigenMeridian⁻¹))^2=2

theorem has_pinned_character {p : ℕ} (prime : p.Prime) (large : 5≤p) (residue : p%3=2) :
    Nonempty (PinnedCharacter p k) := by
  have hnp : 2*p ≠ 0 := by omega
  have : NeZero ((2*p : ℕ) : k) := ⟨by exact_mod_cast hnp⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (2*p)
  obtain ⟨Ψ,q,l,hq,hl,G,dq,dl,hm,hlong,h,hr⟩ := prime_peripheral_eigenvalues prime large residue hz
  let ρ := ((MulAut.conj G).toMonoidHom).comp Ψ
  refine ⟨⟨ρ,q,l,z,hz,?_,?_,?_,dq,dl,h⟩⟩
  · exact (trace_conj _ _).trans hr
  · exact congrArg Subtype.val hm
  · exact congrArg Subtype.val hlong

end Satellite.Crossing

end

section

open Matrix Polynomial
open scoped MatrixGroups
namespace Satellite.Crossing
open KnotBar

variable {k L : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field L]
  [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [IsAlgClosed L]

/-- Three matched bar representations, including the whole representations of each
satellite knot group and the injective polygon-zero polynomial evaluation. -/
def PinnedBarPair (p p' : ℕ) (k L : Type*) [Field k] [Field L] [Algebra k L]
    (U : L) : Prop :=
  ∃ (c : PinnedCharacter p k) (c' : PinnedCharacter p' k) (x y X Y Z : L),
    reading (satelliteU p) (satelliteLongitude p) (baseChange (L := L) c.rep) x y x ∧
    reading (satelliteU p') (satelliteLongitude p') (baseChange (L := L) c'.rep) X Y y ∧
    handleReading X x Y Z ∧ X-algebraMap k L c'.eigenMeridian*Y=U ∧
    Function.Injective (aeval (x^2) : k[X] →ₐ[k] L)

/-- Actual pinned satellites on both knot bars for any two primes 2 mod 3 at least 5. -/
theorem prime_pinned_bars {p p' : ℕ} (prime : p.Prime) (large : 5≤p) (residue : p%3=2)
    (prime' : p'.Prime) (large' : 5≤p') (residue' : p'%3=2) (U : L) (hU : U≠0) :
    PinnedBarPair p p' k L U := by
  obtain ⟨c⟩ := has_pinned_character (k := k) prime large residue
  obtain ⟨c'⟩ := has_pinned_character (k := k) prime' large' residue'
  exact ⟨c,c',matched_bars (satelliteU p) (satelliteLongitude p) (satelliteU p')
    (satelliteLongitude p') c.rep c'.rep _ _ _ _
    c.meridian c.longitude c'.meridian c'.longitude c.meridian_gap c.longitude_gap
    c'.meridian_gap c'.longitude_gap U hU⟩

/-- In particular the marked satellites of the (2,5) and (2,11) companions
support the two knot-bar representations and the free-handle representation. -/
theorem five_eleven_pinned_bars (U : L) (hU : U≠0) : PinnedBarPair 5 11 k L U :=
  prime_pinned_bars (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) U hU

end Satellite.Crossing

end
