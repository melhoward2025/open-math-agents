import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Nat.Prime.Basic

/-! The double-twist knot relator on an explicit Riley chart, following equations (3.2)
and (3.3) of "Exotic four-spheres detected by Khovanov homology". -/
open Matrix
open scoped MatrixGroups

namespace DoubleTwist
variable {K : Type*} [Field K]

/-- The upper triangular meridian in Riley coordinates. -/
def upper (a : K) (h : a ≠ 0) : SL(2,K) :=
  ⟨!![a, 1; 0, a⁻¹], by simp [det_fin_two_of, h]⟩

/-- The lower triangular meridian. Their relative trace is t. -/
def lower (a t : K) (h : a ≠ 0) : SL(2,K) :=
  ⟨!![a, 0; 2 - t, a⁻¹], by simp [det_fin_two_of, h]⟩

def word {G : Type*} [Group G] (u v : G) : G :=
  (v * u⁻¹)^2 * (v⁻¹ * u)^2

def sTrace (c t : K) := 2 + t^2 * (t - 2) * (t + 2 - c^2)
def factor (c t : K) := 1 - t * (t - 1) * (t + 2 - c^2)

theorem meridian_traces (a t : K) (h : a ≠ 0) :
    trace (upper a h).1 = a + a⁻¹ ∧ trace (lower a t h).1 = a + a⁻¹ ∧
    trace (upper a h * (lower a t h)⁻¹).1 = t := by
  refine ⟨by simp [upper, trace_fin_two_of], by simp [lower, trace_fin_two_of], ?_⟩
  change trace (!![a, 1; 0, a⁻¹] * adjugate !![a, 0; 2 - t, a⁻¹]) = t
  rw [adjugate_fin_two_of, mul_fin_two, trace_fin_two_of]
  field_simp
  ring

private def matrixWord (U V : Matrix (Fin 2) (Fin 2) K) :=
  (V * adjugate U)^2 * (adjugate V * U)^2

set_option maxHeartbeats 600000 in
theorem word_trace (a t : K) (h : a ≠ 0) :
    trace (word (upper a h) (lower a t h)).1 = sTrace (a+a⁻¹) t := by
  change trace (matrixWord !![a, 1; 0, a⁻¹] !![a, 0; 2-t, a⁻¹]) = _
  simp only [matrixWord, pow_two, adjugate_fin_two_of, mul_fin_two, trace_fin_two_of, sTrace]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem word_difference (a t : K) (h : a ≠ 0) :
    let U := upper a h
    let V := lower a t h
    let W := word U V
    (W * U).1 - (V * W).1 = factor (a+a⁻¹) t • (U.1 - V.1) := by
  let U : Matrix (Fin 2) (Fin 2) K := !![a, 1; 0, a⁻¹]
  let V : Matrix (Fin 2) (Fin 2) K := !![a, 0; 2-t, a⁻¹]
  change matrixWord U V * U - V * matrixWord U V = _
  simp only [matrixWord, U, V, pow_two, adjugate_fin_two_of, mul_fin_two, upper, lower]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [factor, Matrix.smul_apply] <;> field_simp <;> ring

/-- Coefficients of the n-th power after reducing modulo X² − sX + 1.
The components are S_(n-1)(s) and −S_(n-2)(s), respectively. -/
def coefficients (s : K) : ℕ → K × K
  | 0 => (0, 1)
  | n + 1 => let (p, q) := coefficients s n
             (s*p + q, -p)

private theorem inverse_matrix (W : SL(2,K)) :
    (W⁻¹).1 = trace W.1 • (1 : Matrix (Fin 2) (Fin 2) K) - W.1 := by
  change W.1.adjugate = _
  rw [adjugate_fin_two, trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem square_matrix (W : SL(2,K)) :
    W.1 * W.1 = trace W.1 • W.1 - 1 := by
  have hinv : W.1 * (W⁻¹).1 = 1 := by
    change (W * W⁻¹).1 = _
    simp
  rw [inverse_matrix, mul_sub, Matrix.mul_smul, mul_one] at hinv
  exact eq_sub_of_add_eq (by rw [← hinv]; abel)

private theorem power_matrix (W : SL(2,K)) (n : ℕ) :
    (W^n).1 = (coefficients (trace W.1) n).1 • W.1 +
      (coefficients (trace W.1) n).2 • 1 := by
  induction n with
  | zero => simp [coefficients]
  | succ n ih =>
    rw [pow_succ]
    change (W^n).1 * W.1 = _
    rw [ih, add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, square_matrix]
    simp only [coefficients]
    module

/-- Signed Chebyshev coefficients with W as basis, including negative twists. -/
def signed (s : K) : ℤ → K × K
  | .ofNat n => coefficients s n
  | .negSucc n => let (p,q) := coefficients s (n+1)
                  (-p, s*p+q)

theorem signed_power_matrix (W : SL(2,K)) (n : ℤ) :
    (W^n).1 = (signed (trace W.1) n).1 • W.1 +
      (signed (trace W.1) n).2 • 1 := by
  cases n with
  | ofNat n => simpa [signed] using power_matrix W n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, power_matrix]
    have htrace : trace (W⁻¹).1 = trace W.1 := by
      change trace W.1.adjugate = _
      rw [adjugate_fin_two, trace_fin_two_of, trace_fin_two, add_comm]
    simp only [htrace, signed]
    rw [inverse_matrix]
    module

/-- Equation (3.3) expressed without denominators, for every signed twist. -/
def riley (c t : K) (n : ℤ) : K :=
  let (p,q) := signed (sTrace c t) n
  p * factor c t + q

private def difference (U V : SL(2,K)) (M : Matrix (Fin 2) (Fin 2) K) :=
  M * U.1 - V.1 * M

theorem twisted_difference (a t : K) (h : a ≠ 0) (n : ℤ) :
    let U := upper a h
    let V := lower a t h
    let W := word U V
    difference U V (W^n).1 = riley (a+a⁻¹) t n • (U.1 - V.1) := by
  dsimp only
  rw [signed_power_matrix, word_trace]
  have hw := word_difference a t h
  let U := upper a h
  let V := lower a t h
  let W := word U V
  let C := signed (sTrace (a+a⁻¹) t) n
  change (C.1 • W.1 + C.2 • 1) * U.1 - V.1 * (C.1 • W.1 + C.2 • 1) =
    (C.1 * factor (a+a⁻¹) t + C.2) • (U.1 - V.1)
  have hd : W.1 * U.1 - V.1 * W.1 = factor (a+a⁻¹) t • (U.1 - V.1) := hw
  rw [add_mul, mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, one_mul, mul_one]
  calc
    _ = C.1 • (W.1 * U.1 - V.1 * W.1) + C.2 • (U.1 - V.1) := by module
    _ = _ := by rw [hd]; module

/-- The scalar equation is equivalent to the double-twist matrix relator. -/
theorem relation_iff (a t : K) (h : a ≠ 0) (n : ℤ) :
    let U := upper a h
    let V := lower a t h
    let W := word U V
    W^n * U * (W^n)⁻¹ = V ↔ riley (a+a⁻¹) t n = 0 := by
  dsimp only
  let U := upper a h
  let V := lower a t h
  let W := word U V
  have hd := twisted_difference a t h n
  change difference U V (W^n).1 = riley (a+a⁻¹) t n • (U.1 - V.1) at hd
  change W^n * U * (W^n)⁻¹ = V ↔ _
  rw [mul_inv_eq_iff_eq_mul]
  constructor
  · intro heq
    have hm : difference U V (W^n).1 = 0 := sub_eq_zero.mpr (congrArg Subtype.val heq)
    rw [hm] at hd
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hd.symm
    simpa [U, V, upper, lower] using he
  · intro heq
    rw [heq, zero_smul] at hd
    exact Subtype.ext (sub_eq_zero.mp hd)

inductive Generator where | u | v
  deriving DecidableEq

private def relators (n : ℤ) : Set (FreeGroup Generator) :=
  let u := FreeGroup.of Generator.u
  let v := FreeGroup.of Generator.v
  let W := word u v
  {W^n * u * (W^n)⁻¹ * v⁻¹}

/-- The presentation obtained from the bottom cap of the double-twist diagram. -/
abbrev GroupOf (n : ℤ) := PresentedGroup (relators n)

private def assign (a t : K) (h : a ≠ 0) : Generator → SL(2,K)
  | .u => upper a h
  | .v => lower a t h

/-- Every point of the scalar Riley equation supplies an actual representation of the
presented group with the stated meridians and peripheral-word trace. -/
theorem representation (a t : K) (h : a ≠ 0) (n : ℤ) (hr : riley (a+a⁻¹) t n = 0) :
    ∃ ρ : GroupOf n →* SL(2,K),
      ρ (PresentedGroup.of .u) = upper a h ∧ ρ (PresentedGroup.of .v) = lower a t h ∧
      trace (ρ (word (PresentedGroup.of .u) (PresentedGroup.of .v))).1 = sTrace (a+a⁻¹) t := by
  have hw := (relation_iff a t h n).mpr hr
  let f := assign a t h
  have hk : ∀ r ∈ relators n, FreeGroup.lift f r = 1 := by
    rintro r (rfl : r = _)
    simpa [word, f, assign] using (mul_inv_eq_one.mpr hw)
  let ρ : GroupOf n →* SL(2,K) := PresentedGroup.toGroup hk
  have hu : ρ (PresentedGroup.of .u) = upper a h := PresentedGroup.toGroup.of hk
  have hv : ρ (PresentedGroup.of .v) = lower a t h := PresentedGroup.toGroup.of hk
  refine ⟨ρ, hu, hv, ?_⟩
  simpa [word, hu, hv] using word_trace a t h

/-- Negative determinant of the additive commutator is the discriminant d₀. -/
theorem commutator_det (a t : K) (h : a ≠ 0) :
    let U := (upper a h).1
    let V := (lower a t h).1
    (U*V - V*U).det = -(t-2)*(t+2-(a+a⁻¹)^2) := by
  dsimp only [upper, lower]
  simp [det_fin_two]
  field_simp
  ring

/-- The cleared equations (3.4) imply (3.3), with L*t*(t−2)=t−1 the equation
obtained after substituting y=1/t. These identities require no division. -/
theorem riley_of_curve {c t s L : K} {n : ℤ} (hs : s = sTrace c t)
    (hL : (signed s n).1 * L * (s-2) = (signed s n).1 + (signed s n).2)
    (hquad : L*t*(t-2) = t-1) : riley c t n = 0 := by
  subst s
  let C := signed (sTrace c t) n
  change C.1 * L * (sTrace c t-2) = C.1 + C.2 at hL
  change C.1 * factor c t + C.2 = 0
  unfold sTrace at hL
  unfold factor
  linear_combination -hL + C.1*t*(t+2-c^2)*hquad

/-- Generic points of the cleared character curve have actual, nontriangularizable
representatives. The signed twist number and the longitude-word trace are retained. -/
theorem representation_of_curve [CharZero K] [IsAlgClosed K] {c t s L : K} {n : ℤ}
    (hs : s = sTrace c t)
    (hL : (signed s n).1 * L * (s-2) = (signed s n).1 + (signed s n).2)
    (hquad : L*t*(t-2) = t-1) (hirr : (t-2)*(t+2-c^2) ≠ 0) :
    ∃ ρ : GroupOf n →* SL(2,K),
      let U := ρ (PresentedGroup.of .u)
      let V := ρ (PresentedGroup.of .v)
      trace U.1 = c ∧ trace V.1 = c ∧ trace (U*V⁻¹).1 = t ∧
      trace (word U V).1 = s ∧ (U.1*V.1 - V.1*U.1).det ≠ 0 := by
  obtain ⟨D, hD⟩ := IsAlgClosed.exists_pow_nat_eq (c^2-4) (by decide : 0 < 2)
  let a := (c+D)/2
  let b := (c-D)/2
  have hprod : a*b = 1 := by dsimp [a,b]; linear_combination -hD/4
  have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hb : a⁻¹ = b := by apply (mul_left_cancel₀ ha); simpa [ha] using hprod.symm
  have hc : a+a⁻¹ = c := by rw [hb]; dsimp [a,b]; ring
  obtain ⟨ρ,hu,hv,_⟩ := representation a t ha n (hc ▸ riley_of_curve hs hL hquad)
  refine ⟨ρ, ?_⟩
  dsimp only
  rw [hu,hv]
  obtain ⟨h1,h2,h3⟩ := meridian_traces a t ha
  refine ⟨h1.trans hc, h2.trans hc, h3, ?_, ?_⟩
  · rw [word_trace, hc, ← hs]
  · rw [commutator_det, hc, neg_mul]
    exact neg_ne_zero.mpr hirr

/-- An explicit characteristic-zero point on D(−10) whose two meridians have no
common eigenline and whose peripheral crossing-circle word has trace one. -/
theorem minus_ten_witness [CharZero K] [IsAlgClosed K] :
    ∃ (c : K) (ρ : GroupOf (-10) →* SL(2,K)),
      let U := ρ (PresentedGroup.of .u)
      let V := ρ (PresentedGroup.of .v)
      c^2 = 2 ∧ trace U.1 = c ∧ trace V.1 = c ∧ trace (U*V⁻¹).1 = 1 ∧
      trace (word U V).1 = 1 ∧ (U.1*V.1 - V.1*U.1).det ≠ 0 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by decide : 0 < 2)
  have hs : (1 : K) = sTrace c 1 := by simp [sTrace,hc]
  have hL : (signed (1:K) (-10)).1 * 0 * (1-2) =
      (signed (1:K) (-10)).1 + (signed (1:K) (-10)).2 := by
    rw [show (-10 : ℤ) = Int.negSucc 9 from rfl]
    norm_num [signed,coefficients]
  have hquad : (0:K) * 1 * (1-2) = 1-1 := by ring
  have hirr : ((1:K)-2)*(1+2-c^2) ≠ 0 := by rw [hc]; norm_num
  obtain ⟨ρ,hρ⟩ := representation_of_curve hs hL hquad hirr
  exact ⟨c, ρ, hc, hρ⟩

/-- For the p=5 companion, the trace-one point avoids the exceptional value for
every choice of primitive tenth root specifying the braid-axis character. -/
theorem trace_one_avoids_exception {z : K} (hz : IsPrimitiveRoot z 10) :
    (1 : K)^2 ≠ -((z^2)⁻¹-z^2)^2 := by
  intro bad
  have hz0 : z ≠ 0 := hz.ne_zero (by decide)
  have hpoly : z^8-z^4+1=0 := by
    field_simp [hz0] at bad
    linear_combination bad
  have h12 : z^12 = -1 := by linear_combination (z^4+1) * hpoly
  have h24 : z^24 = 1 := by calc
    z^24 = (z^12)^2 := by ring
    _ = 1 := by rw [h12]; ring
  have hdiv := hz.dvd_of_pow_eq_one 24 h24
  norm_num at hdiv

private theorem rel_in_group (n : ℤ) :
    let u : GroupOf n := PresentedGroup.of .u
    let v : GroupOf n := PresentedGroup.of .v
    (word u v)^n * u * ((word u v)^n)⁻¹ = v := by
  let u := FreeGroup.of Generator.u
  let v := FreeGroup.of Generator.v
  let r := (word u v)^n * u * ((word u v)^n)⁻¹ * v⁻¹
  have hr := PresentedGroup.one_of_mem (rels := relators n) (x := r) (Set.mem_singleton _)
  apply mul_inv_eq_one.mp
  simpa [r,u,v,word,PresentedGroup.of] using hr

private def genMap {G : Type*} (U V : G) : Generator → G | .u => U | .v => V

private theorem of_pair {G : Type*} [Group G] (U V : G) (n : ℤ)
    (h : (word U V)^n * U * ((word U V)^n)⁻¹ = V) :
    ∃ ρ : GroupOf n →* G, ρ (PresentedGroup.of .u) = U ∧ ρ (PresentedGroup.of .v) = V := by
  have hk : ∀ r ∈ relators n, FreeGroup.lift (genMap U V) r = 1 := by
    rintro r (rfl : r = _)
    simpa [word,genMap] using mul_inv_eq_one.mpr h
  exact ⟨PresentedGroup.toGroup hk, PresentedGroup.toGroup.of hk, PresentedGroup.toGroup.of hk⟩

/-- A trace-one determinant-one matrix has sixth power equal to the identity. -/
theorem sixth_power {W : SL(2,K)} (h : W.1.trace = 1) : W^6 = 1 := by
  have hs := square_matrix W
  rw [h,one_smul] at hs
  have h3 : W^3 = -1 := by
    apply Subtype.ext
    rw [show (3:ℕ) = 2+1 from rfl, pow_succ, pow_two]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one]
    rw [hs,sub_mul,hs,one_mul]
    abel
  calc W^6 = (W^3)^2 := by rw [← pow_mul]
       _ = 1 := by rw [h3]; simp

/-- The same pair of meridians gives representations at every twist number congruent
to −10 modulo six. For p ≡ 2 (mod 3), the signed filling n=−2p is in this family. -/
theorem periodic_witness [CharZero K] [IsAlgClosed K] {n : ℤ} (k : ℤ) (hn : n = -10+6*k) :
    ∃ (c : K) (U V : SL(2,K)) (ρ : GroupOf n →* SL(2,K)),
      ρ (PresentedGroup.of .u) = U ∧ ρ (PresentedGroup.of .v) = V ∧ c^2 = 2 ∧
      trace U.1 = c ∧ trace V.1 = c ∧ trace (U*V⁻¹).1 = 1 ∧
      trace (word U V).1 = 1 ∧ (U.1*V.1 - V.1*U.1).det ≠ 0 := by
  obtain ⟨c,σ,hc,hu,hv,ht,hs,hd⟩ := minus_ten_witness (K := K)
  let U := σ (PresentedGroup.of .u)
  let V := σ (PresentedGroup.of .v)
  let W := word U V
  have orig := congrArg σ (rel_in_group (-10))
  have hold : W^(-10:ℤ) * U * (W^(-10:ℤ))⁻¹ = V := by
    simpa [W,U,V,word] using orig
  have h6 : W^(6:ℤ) = 1 := by exact_mod_cast sixth_power hs
  have hw : W^n = W^(-10:ℤ) := by rw [hn,zpow_add,zpow_mul,h6]; simp
  obtain ⟨ρ,hU,hV⟩ := of_pair U V n (by change W^n * U * (W^n)⁻¹ = V; rwa [hw])
  exact ⟨c,U,V,ρ,hU,hV,hc,hu,hv,ht,hs,hd⟩

theorem filling_period (p : ℕ) (hp : p % 3 = 2) :
    -((2*p : ℕ) : ℤ) = -10+6*(1-((p/3 : ℕ):ℤ)) := by omega


/-- Every admissible companion-axis eigenvalue at an odd prime at least five accepts
meridian trace one. A failure would force its m-th power to have order dividing twelve. -/
theorem trace_one_avoids_all_prime_companions {K : Type*} [Field K] {p m : ℕ}
    (prime : p.Prime) (large : 5 ≤ p) (half : p = 2*m+1)
    {z : K} (hz : IsPrimitiveRoot z (2*p)) :
    (1 : K)^2 ≠ -((z^m)⁻¹-z^m)^2 := by
  let a := z ^ m
  have ha : a ≠ 0 := pow_ne_zero _ (hz.ne_zero (by omega))
  intro bad
  change (1 : K)^2 = -(a⁻¹-a)^2 at bad
  have poly : a^4-a^2+1=0 := by
    field_simp [ha] at bad
    linear_combination bad
  have h6 : a^6 = -1 := by linear_combination (a^2+1)*poly
  have h12 : a^12 = 1 := by rw [show 12=6*2 by decide, pow_mul, h6]; ring
  have hpow : z ^ (12*m) = 1 := by
    rw [Nat.mul_comm, pow_mul]
    exact h12
  have pd : p ∣ 12*m := (dvd_mul_left p 2).trans (hz.dvd_of_pow_eq_one _ hpow)
  have ps : p ∣ 6*p - 12*m := Nat.dvd_sub (dvd_mul_left p 6) pd
  have six : 6*p - 12*m = 6 := by omega
  rw [six] at ps
  obtain h2 | h3 := prime.dvd_mul.mp (show p ∣ 2*3 from ps)
  · have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega

end DoubleTwist

#print axioms DoubleTwist.relation_iff
#print axioms DoubleTwist.representation_of_curve
#print axioms DoubleTwist.minus_ten_witness
#print axioms DoubleTwist.trace_one_avoids_exception
#print axioms DoubleTwist.periodic_witness

#print axioms DoubleTwist.trace_one_avoids_all_prime_companions
