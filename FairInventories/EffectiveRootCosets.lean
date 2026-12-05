import FairInventories.EffectiveRootSpan
import FairInventories.EffectiveDenseDecision

namespace FairInventories
namespace EffectiveBasis
namespace AlgebraicInput

open scoped BigOperators

noncomputable def generatorHom (D : RootData) {t : ℕ} (g : Fin t → RootField D) : (Fin t → ℤ) →+ ℝ where
  toFun m := ∑ j, embed D (g j) * (m j : ℝ)
  map_zero' := by simp
  map_add' := by intro m n; simp [mul_add, Finset.sum_add_distrib]

noncomputable def generatedGroup (D : RootData) {t : ℕ} (g : Fin t → RootField D) : AddSubgroup ℝ := (generatorHom D g).range

def decideGeneratedGroup (D : RootData) {t : ℕ} (g : Fin t → RootField D) (x : RootField D) :
    Decidable (embed D x ∈ generatedGroup D g) := decideIntegerSpan D g x

theorem generator_mem (D : RootData) {t : ℕ} (g : Fin t → RootField D) (j : Fin t) :
    embed D (g j) ∈ generatedGroup D g := by
  refine ⟨Pi.single j 1, ?_⟩
  simp [generatorHom, Pi.single_apply]

theorem coset_constraints_iff_integer_lifts (D : RootData) {m t : ℕ} (g : Fin t → RootField D)
    (ξ : Fin m → RootField D) (c : Fin m → Fin m → RootField D) :
    (∃ y : Fin m → ℝ, (∀ a, y a - embed D (ξ a) ∈ generatedGroup D g) ∧
      ∀ a b, y b - y a ≤ embed D (c a b)) ↔
    ∃ z : Fin m → Fin t → ℤ, ∀ a b,
      (∑ j, g j * ((z b j - z a j : ℤ) : RootField D)) ≤ c a b - ξ b + ξ a := by
  classical
  constructor
  · rintro ⟨y, hy, hc⟩
    have hz : ∀ a, ∃ z : Fin t → ℤ, (∑ j, embed D (g j) * (z j : ℝ)) = y a - embed D (ξ a) := hy
    choose z hz using hz
    refine ⟨z, fun a b => ?_⟩
    apply (root_le_iff D _ _).mp
    simp only [map_sum, map_mul, map_intCast, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, map_add, map_sub]
    rw [hz b, hz a]
    linarith [hc a b]
  · rintro ⟨z, hz⟩
    let y : Fin m → ℝ := fun a => embed D (ξ a) + ∑ j, embed D (g j) * (z a j : ℝ)
    refine ⟨y, fun a => ⟨z a, by simp [generatorHom, y]⟩, fun a b => ?_⟩
    have hh := (root_le_iff D _ _).mpr (hz a b)
    simp only [map_sum, map_mul, map_intCast, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, map_add, map_sub] at hh
    dsimp [y]
    linarith

theorem rational_generators_constraints (D : RootData) {m t : ℕ} (g : Fin t → RootField D)
    (unit : RootField D) (hunit : 0 < unit) (r : Fin t → ℚ)
    (hg : ∀ j, g j = (r j : RootField D) * unit)
    (ξ : Fin m → RootField D) (c : Fin m → Fin m → RootField D) :
    let den := equationDenominator r 0
    let weights := fun j => clearRational den (r j)
    let step := unit / (den : RootField D)
    (∃ y : Fin m → ℝ, (∀ a, y a - embed D (ξ a) ∈ generatedGroup D g) ∧
      ∀ a b, y b - y a ≤ embed D (c a b)) ↔
    ∃ z : Fin m → Fin t → ℤ, ∀ a b,
      (∑ j, weights j * (z b j - z a j)) ≤ ⌊(c a b - ξ b + ξ a) / step⌋ := by
  dsimp only
  let den := equationDenominator r 0
  let weights := fun j => clearRational den (r j)
  let step : RootField D := unit / (den : RootField D)
  have hden : 0 < den := equationDenominator_pos r 0
  have hdenK : (0 : RootField D) < den := by exact_mod_cast hden
  have hstep : 0 < step := div_pos hunit hdenK
  have hw : ∀ j, (weights j : RootField D) = (den : RootField D) * (r j : RootField D) := by
    intro j
    exact_mod_cast clearRational_cast den (r j) ((equation_denominator_dvd r 0).2 j)
  have hgj : ∀ j, g j = step * (weights j : RootField D) := by
    intro j
    rw [hg j, hw j]
    dsimp [step]
    field_simp
  rw [coset_constraints_iff_integer_lifts D g ξ c]
  apply exists_congr
  intro z
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  have hsum : (∑ j, g j * ((z b j - z a j : ℤ) : RootField D)) =
      step * ((∑ j, weights j * (z b j - z a j) : ℤ) : RootField D) := by
    simp only [hgj, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]
  rw [hsum]
  rw [mul_comm step]
  exact (le_div_iff₀ hstep :
    ((∑ j, weights j * (z b j - z a j) : ℤ) : RootField D) ≤ (c a b - ξ b + ξ a) / step ↔
    ((∑ j, weights j * (z b j - z a j) : ℤ) : RootField D) * step ≤ c a b - ξ b + ξ a).symm.trans Int.le_floor.symm

def decideRationalGeneratorConstraints (D : RootData) {m t : ℕ} (g : Fin t → RootField D)
    (unit : RootField D) (hunit : 0 < unit) (r : Fin t → ℚ)
    (hg : ∀ j, g j = (r j : RootField D) * unit)
    (ξ : Fin m → RootField D) (c : Fin m → Fin m → RootField D) :
    Decidable (∃ y : Fin m → ℝ, (∀ a, y a - embed D (ξ a) ∈ generatedGroup D g) ∧
      ∀ a b, y b - y a ≤ embed D (c a b)) := by
  let den := equationDenominator r 0
  let weights := fun j => clearRational den (r j)
  let step : RootField D := unit / (den : RootField D)
  let bounds := fun a b => ⌊(c a b - ξ b + ξ a) / step⌋
  letI := decideLatticeDifferences weights bounds
  apply decidable_of_iff (∃ z : Fin m → Fin t → ℤ, ∀ a b,
    (∑ j, weights j * (z b j - z a j)) ≤ bounds a b)
  exact (rational_generators_constraints D g unit hunit r hg ξ c).symm

theorem dense_of_irrational_generator (D : RootData) {t : ℕ} (g : Fin t → RootField D)
    (unit : RootField D) (hunit : embed D unit ∈ generatedGroup D g) (j : Fin t)
    (hirr : ratValue? D (g j / unit) = none) : Dense (generatedGroup D g : Set ℝ) := by
  have hratio : Irrational (embed D (g j) / embed D unit) := by
    rintro ⟨r, hr⟩
    have hh : ratValue? D (g j / unit) = some r := (ratValue_spec D _ r).mpr (by
      rw [map_div₀]
      exact hr.symm)
    rw [hirr] at hh
    cases hh
  have hsub : AddSubgroup.closure {embed D (g j), embed D unit} ≤ generatedGroup D g := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact generator_mem D g j
    · exact Set.mem_singleton_iff.mp hx ▸ hunit
  exact (dense_addSubgroupClosure_pair_iff.mpr hratio).mono hsub

/-- Full discrete/dense utility-coset decision, with all arithmetic implemented in the common field. -/
def decideCosetConstraints (D : RootData) {m t : ℕ} (g : Fin t → RootField D)
    (ξ : Fin m → RootField D) (c : Fin m → Fin m → RootField D) (a₀ : Fin m) :
    Decidable (∃ y : Fin m → ℝ, (∀ a, y a - embed D (ξ a) ∈ generatedGroup D g) ∧
      ∀ a b, y b - y a ≤ embed D (c a b)) := by
  by_cases hnonzero : ∃ j, g j ≠ 0
  · let S := Finset.univ.filter fun j => g j ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨k, hk⟩ := hnonzero
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    let j := S.min' hS
    have hj : g j ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
    let unit := if 0 < g j then g j else -g j
    have hunit : 0 < unit := by
      dsimp [unit]
      split_ifs with hp
      · exact hp
      · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hj)
    have hunitmem : embed D unit ∈ generatedGroup D g := by
      dsimp [unit]
      split_ifs
      · exact generator_mem D g j
      · simpa only [map_neg] using (generatedGroup D g).neg_mem (generator_mem D g j)
    by_cases hall : ∀ k, (ratValue? D (g k / unit)).isSome
    · let r : Fin t → ℚ := fun k => (ratValue? D (g k / unit)).get (hall k)
      have hr : ∀ k, g k = (r k : RootField D) * unit := by
        intro k
        have hh := (ratValue_eq_some_iff D (g k / unit) (r k)).mp (Option.some_get (hall k)).symm
        exact (div_eq_iff hunit.ne').mp hh
      exact decideRationalGeneratorConstraints D g unit hunit r hr ξ c
    · have hex : ∃ k, ratValue? D (g k / unit) = none := by
        push Not at hall
        obtain ⟨k, hk⟩ := hall
        exact ⟨k, not_not.mp (Option.isSome_iff_ne_none.not.mp hk)⟩
      have hdense : Dense (generatedGroup D g : Set ℝ) := by
        obtain ⟨k, hk⟩ := hex
        exact dense_of_irrational_generator D g unit hunitmem k hk
      let membership : RootField D → Bool := fun x => @decide (embed D x ∈ generatedGroup D g) (decideGeneratedGroup D g x)
      let code := denseFiniteCode c ξ a₀ membership
      have hs : code = true ↔ ∃ y : Fin m → ℝ, (∀ a, y a - embed D (ξ a) ∈ generatedGroup D g) ∧
          ∀ a b, y b - y a ≤ embed D (c a b) :=
        denseFiniteCode_spec (embed D) (strictMono_embed D) (generatedGroup D g) hdense membership
          (fun x => @decide_eq_true_iff (embed D x ∈ generatedGroup D g) (decideGeneratedGroup D g x)) c ξ a₀
      exact if hcode : code = true then isTrue (hs.mp hcode) else isFalse (fun h => hcode (hs.mpr h))
  · have hg : ∀ j, g j = 0 := by simpa only [not_exists, not_not] using hnonzero
    exact decideRationalGeneratorConstraints D g 1 (by norm_num) 0
      (by intro j; simp [hg]) ξ c

end AlgebraicInput
end EffectiveBasis
end FairInventories
