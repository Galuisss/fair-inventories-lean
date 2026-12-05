import FairInventories.EffectiveDifferenceVertices

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators
open Set

variable {A K : Type*} [Fintype A] [DecidableEq A]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem walkCost_map_hom {graph : SimpleGraph A} (e : K →+* ℝ) (w : A → A → K)
    {a b : A} (path : graph.Walk a b) :
    e (walkCost w path) = walkCost (fun a b => e (w a b)) path := by
  induction path with
  | nil => exact map_zero e
  | cons h tail ih => simp only [walkCost, map_add, ih]

theorem codedPotential_map (e : K →+* ℝ) (c : A → A → K) (a₀ : A) (code : PotentialCode A a₀) :
    (fun a => e (codedPotential c a₀ code a)) = codedPotential (fun a b => e (c a b)) a₀ code := by
  ext a
  simp only [codedPotential, map_neg, walkCost_map_hom]
  congr 2
  ext b d
  simp only [edgeChoice]
  split <;> simp

def feasibleCodes (c : A → A → K) (a₀ : A) : Finset (PotentialCode A a₀) :=
  Finset.univ.filter fun code => codedPotential c a₀ code a₀ = 0 ∧
    ∀ a b, codedPotential c a₀ code b - codedPotential c a₀ code a ≤ c a b

theorem mem_feasibleCodes (e : K →+* ℝ) (he : StrictMono e) (c : A → A → K)
    (a₀ : A) (code : PotentialCode A a₀) :
    code ∈ feasibleCodes c a₀ ↔ codedPotential (fun a b => e (c a b)) a₀ code ∈
      PotentialSet (fun a b => e (c a b)) a₀ := by
  rw [← codedPotential_map]
  simp only [feasibleCodes, Finset.mem_filter, Finset.mem_univ, true_and, PotentialSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h₀, h⟩
    refine ⟨by simp [h₀], fun a b => ?_⟩
    simpa only [← map_sub] using he.monotone (h a b)
  · rintro ⟨h₀, h⟩
    refine ⟨e.injective (by simpa only [map_zero] using h₀), fun a b => ?_⟩
    apply he.le_iff_le.mp
    simpa only [map_sub] using h a b

def averagePotential (c : A → A → K) (a₀ : A) : A → K :=
  fun a => (∑ code ∈ feasibleCodes c a₀, codedPotential c a₀ code a) / (feasibleCodes c a₀).card

theorem average_difference_sum (c : A → A → K) (a₀ : A) (hcodes : (feasibleCodes c a₀).Nonempty)
    (a b : A) :
    (∑ code ∈ feasibleCodes c a₀, (codedPotential c a₀ code b - codedPotential c a₀ code a)) =
      ((feasibleCodes c a₀).card : K) * (averagePotential c a₀ b - averagePotential c a₀ a) := by
  have hn : ((feasibleCodes c a₀).card : K) ≠ 0 := by exact_mod_cast hcodes.card_pos.ne'
  simp only [averagePotential, Finset.sum_sub_distrib]
  field_simp

theorem averagePotential_feasible (c : A → A → K) (a₀ : A) (hcodes : (feasibleCodes c a₀).Nonempty) :
    averagePotential c a₀ a₀ = 0 ∧ ∀ a b, averagePotential c a₀ b - averagePotential c a₀ a ≤ c a b := by
  constructor
  · simp only [averagePotential, div_eq_zero_iff]
    left
    exact Finset.sum_eq_zero fun code hc => (Finset.mem_filter.mp hc).2.1
  · intro a b
    have hh := Finset.sum_le_sum (s := feasibleCodes c a₀)
      (fun code hc => (Finset.mem_filter.mp hc).2.2 a b)
    rw [average_difference_sum c a₀ hcodes a b] at hh
    simp only [Finset.sum_const, nsmul_eq_mul] at hh
    exact (mul_le_mul_iff_right₀ (by exact_mod_cast hcodes.card_pos : (0 : K) < (feasibleCodes c a₀).card)).mp hh

/-- Pairs whose difference is the same at every feasible coded vertex. -/
def forcedDifference (c : A → A → K) (a₀ a b : A) : Prop :=
  ∀ code ∈ feasibleCodes c a₀,
    codedPotential c a₀ code b - codedPotential c a₀ code a = averagePotential c a₀ b - averagePotential c a₀ a

instance forcedDifferenceDecidable (c : A → A → K) (a₀ a b : A) : Decidable (forcedDifference c a₀ a b) := by
  unfold forcedDifference
  infer_instance

theorem average_strict_of_not_forced (c : A → A → K) (a₀ : A)
    (hcodes : (feasibleCodes c a₀).Nonempty) {a b : A} (hn : ¬ forcedDifference c a₀ a b) :
    averagePotential c a₀ b - averagePotential c a₀ a < c a b := by
  have hweak := (averagePotential_feasible c a₀ hcodes).2 a b
  apply lt_of_le_of_ne hweak
  intro heq
  apply hn
  intro code hc
  have hle := (Finset.mem_filter.mp hc).2.2 a b
  by_contra hneq
  have hlt : codedPotential c a₀ code b - codedPotential c a₀ code a < c a b :=
    lt_of_le_of_ne hle (by simpa only [heq] using hneq)
  have hs := Finset.sum_lt_sum (s := feasibleCodes c a₀)
    (fun code hc => (Finset.mem_filter.mp hc).2.2 a b) ⟨code, hc, hlt⟩
  rw [average_difference_sum c a₀ hcodes a b, heq] at hs
  simpa only [Finset.sum_const, nsmul_eq_mul, lt_self_iff_false] using hs

theorem forcedDifference_real (e : K →+* ℝ) (he : StrictMono e) (c : A → A → K) (a₀ : A)
    {a b : A} (hf : forcedDifference c a₀ a b) {p : A → ℝ}
    (hp : p ∈ PotentialSet (fun a b => e (c a b)) a₀) :
    p b - p a = e (averagePotential c a₀ b - averagePotential c a₀ a) := by
  let L : (A → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) b) -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) a
  obtain ⟨high, hh, hhigh⟩ := exists_coded_maximizer (fun a b => e (c a b)) a₀ L hp
  obtain ⟨low, hl, hlow⟩ := exists_coded_maximizer (fun a b => e (c a b)) a₀ (-L) hp
  have hhF := (mem_feasibleCodes e he c a₀ high).mpr hh
  have hlF := (mem_feasibleCodes e he c a₀ low).mpr hl
  have hhc : codedPotential (fun a b => e (c a b)) a₀ high b -
      codedPotential (fun a b => e (c a b)) a₀ high a = e (averagePotential c a₀ b - averagePotential c a₀ a) := by
    rw [← codedPotential_map e c a₀ high]
    simpa only [map_sub] using congrArg e (hf high hhF)
  have hlc : codedPotential (fun a b => e (c a b)) a₀ low b -
      codedPotential (fun a b => e (c a b)) a₀ low a = e (averagePotential c a₀ b - averagePotential c a₀ a) := by
    rw [← codedPotential_map e c a₀ low]
    simpa only [map_sub] using congrArg e (hf low hlF)
  change p b - p a ≤ codedPotential (fun a b => e (c a b)) a₀ high b -
    codedPotential (fun a b => e (c a b)) a₀ high a at hhigh
  change -(p b - p a) ≤ -(codedPotential (fun a b => e (c a b)) a₀ low b -
    codedPotential (fun a b => e (c a b)) a₀ low a) at hlow
  rw [hhc] at hhigh
  rw [hlc] at hlow
  linarith

def forcedSetoid (c : A → A → K) (a₀ : A) : Setoid A where
  r := forcedDifference c a₀
  iseqv := by
    constructor
    · intro a code _
      simp
    · intro a b hab code hc
      have hh := hab code hc
      linarith
    · intro a b d hab hbd code hc
      have hh := hab code hc
      have hh' := hbd code hc
      linarith

/-- Dense-coset feasibility is a finite set of forced-difference membership tests. -/
theorem dense_constraints_iff_finite_tests (e : K →+* ℝ) (he : StrictMono e)
    (Γ : AddSubgroup ℝ) (hΓ : Dense (Γ : Set ℝ)) (c : A → A → K) (ξ : A → K) (a₀ : A)
    (hcodes : (feasibleCodes c a₀).Nonempty) :
    (∃ y : A → ℝ, (∀ a, y a - e (ξ a) ∈ Γ) ∧ ∀ a b, y b - y a ≤ e (c a b)) ↔
      ∀ a b, forcedDifference c a₀ a b →
        e ((averagePotential c a₀ a - ξ a) - (averagePotential c a₀ b - ξ b)) ∈ Γ := by
  classical
  constructor
  · rintro ⟨y, hy, hc⟩ a b hab
    let p : A → ℝ := fun a => y a - y a₀
    have hp : p ∈ PotentialSet (fun a b => e (c a b)) a₀ :=
      ⟨sub_self _, fun a b => by simpa only [p, sub_sub_sub_cancel_right] using hc a b⟩
    have hf := forcedDifference_real e he c a₀ hab hp
    have hmem := Γ.sub_mem (hy a) (hy b)
    convert hmem using 1
    simp only [map_sub]
    dsimp [p] at hf
    rw [map_sub] at hf
    linarith
  · intro htest
    let B := Quotient (forcedSetoid c a₀)
    let f : A → B := Quotient.mk (forcedSetoid c a₀)
    letI : Fintype B := Quotient.fintype _
    have havg := averagePotential_feasible c a₀ hcodes
    have hweak : ∀ a b, f a = f b →
        e (averagePotential c a₀ b) - e (averagePotential c a₀ a) ≤ e (c a b) := by
      intro a b _
      simpa only [map_sub] using he.monotone (havg.2 a b)
    have hstrict : ∀ a b, f a ≠ f b →
        e (averagePotential c a₀ b) - e (averagePotential c a₀ a) < e (c a b) := by
      intro a b hab
      have hn : ¬ forcedDifference c a₀ a b := fun h => hab (Quotient.sound h)
      simpa only [map_sub] using he (average_strict_of_not_forced c a₀ hcodes hn)
    have hcompatible : ∀ a b, f a = f b →
        (e (averagePotential c a₀ a) - e (ξ a)) -
          (e (averagePotential c a₀ b) - e (ξ b)) ∈ Γ := by
      intro a b hab
      simpa only [map_sub] using htest a b (Quotient.exact hab)
    obtain ⟨y, hy, hc, _⟩ := dense_coset_difference_constraints Γ hΓ f Quotient.mk_surjective
      (fun a => e (ξ a)) (fun a => e (averagePotential c a₀ a)) (fun a b => e (c a b))
      hweak hstrict hcompatible
    exact ⟨y, hy, hc⟩

/-- A terminating dense-coset decision procedure once the generated group's membership is decidable. -/
def decideDenseConstraints (e : K →+* ℝ) (he : StrictMono e)
    (Γ : AddSubgroup ℝ) (hΓ : Dense (Γ : Set ℝ)) (decMem : ∀ x : K, Decidable (e x ∈ Γ))
    (c : A → A → K) (ξ : A → K) (a₀ : A) :
    Decidable (∃ y : A → ℝ, (∀ a, y a - e (ξ a) ∈ Γ) ∧ ∀ a b, y b - y a ≤ e (c a b)) := by
  by_cases hcodes : (feasibleCodes c a₀).Nonempty
  · letI (x : K) := decMem x
    apply decidable_of_iff (∀ a b, forcedDifference c a₀ a b →
      e ((averagePotential c a₀ a - ξ a) - (averagePotential c a₀ b - ξ b)) ∈ Γ)
    exact (dense_constraints_iff_finite_tests e he Γ hΓ c ξ a₀ hcodes).symm
  · exact isFalse (by
      rintro ⟨y, _, hy⟩
      let p : A → ℝ := fun a => y a - y a₀
      have hp : p ∈ PotentialSet (fun a b => e (c a b)) a₀ :=
        ⟨sub_self _, fun a b => by simpa only [p, sub_sub_sub_cancel_right] using hy a b⟩
      obtain ⟨code, hcode, _⟩ := exists_coded_maximizer (fun a b => e (c a b)) a₀ 0 hp
      exact hcodes ⟨code, (mem_feasibleCodes e he c a₀ code).mpr hcode⟩)


/-- The finite dense-coset computation, independent of any semantic real embedding. -/
def denseFiniteCode (c : A → A → K) (ξ : A → K) (a₀ : A) (membership : K → Bool) : Bool :=
  if (feasibleCodes c a₀).Nonempty then
    decide (∀ a b, forcedDifference c a₀ a b →
      membership ((averagePotential c a₀ a - ξ a) - (averagePotential c a₀ b - ξ b)) = true)
  else false

theorem denseFiniteCode_spec (e : K →+* ℝ) (he : StrictMono e)
    (Γ : AddSubgroup ℝ) (hΓ : Dense (Γ : Set ℝ)) (membership : K → Bool)
    (hmem : ∀ x, membership x = true ↔ e x ∈ Γ)
    (c : A → A → K) (ξ : A → K) (a₀ : A) :
    denseFiniteCode c ξ a₀ membership = true ↔
      ∃ y : A → ℝ, (∀ a, y a - e (ξ a) ∈ Γ) ∧ ∀ a b, y b - y a ≤ e (c a b) := by
  by_cases hcodes : (feasibleCodes c a₀).Nonempty
  · simp only [denseFiniteCode, if_pos hcodes, decide_eq_true_eq]
    rw [dense_constraints_iff_finite_tests e he Γ hΓ c ξ a₀ hcodes]
    simp only [hmem]
  · simp only [denseFiniteCode, if_neg hcodes, Bool.false_eq_true, false_iff]
    rintro ⟨y, _, hy⟩
    let p : A → ℝ := fun a => y a - y a₀
    have hp : p ∈ PotentialSet (fun a b => e (c a b)) a₀ :=
      ⟨sub_self _, fun a b => by simpa only [p, sub_sub_sub_cancel_right] using hy a b⟩
    obtain ⟨code, hcode, _⟩ := exists_coded_maximizer (fun a b => e (c a b)) a₀ 0 hp
    exact hcodes ⟨code, (mem_feasibleCodes e he c a₀ code).mpr hcode⟩

end EffectiveBasis
end FairInventories
