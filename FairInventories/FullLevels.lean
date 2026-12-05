import FairInventories.FullRounding

namespace FairInventories

namespace FullSupport

theorem choose_coin_levels {A : Type*} [Fintype A] [DecidableEq A]
    (C₀ : Finset A) (h : A → ℝ) {r : ℕ} (hr : r ≤ Fintype.card A)
    (hsmall : 2 * C₀.card ≤ Fintype.card A) :
    ∃ U : Finset A, U.card = r ∧ (C₀ ⊆ U ∨ Disjoint C₀ U) ∧
      ∀ i ∈ U, ∀ j ∉ U, i ∉ C₀ → j ∉ C₀ → h i ≤ h j := by
  classical
  let B := Finset.univ \ C₀
  have hC₀card : C₀.card ≤ Fintype.card A := Finset.card_le_card (Finset.subset_univ _)
  have hBcard : B.card = Fintype.card A - C₀.card := by
    simpa only [B, Finset.card_univ] using
      Finset.card_sdiff_of_subset (Finset.subset_univ C₀)
  by_cases hrB : r ≤ B.card
  · obtain ⟨U, hUB, hU, horder⟩ := exists_lowest_subfinset B h hrB
    refine ⟨U, hU, Or.inr ?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro i hiC hiU
      have hi := Finset.mem_sdiff.mp (hUB hiU)
      exact hi.2 hiC
    · intro i hi j hj _ hjC
      exact horder i hi j (by simp [B, hjC]) hj
  · have hrC : C₀.card ≤ r := by omega
    have hrest : r - C₀.card ≤ B.card := by omega
    obtain ⟨T, hTB, hT, horder⟩ := exists_lowest_subfinset B h hrest
    let U := C₀ ∪ T
    have hdis : Disjoint C₀ T := by
      apply Finset.disjoint_left.mpr
      intro i hiC hiT
      exact (Finset.mem_sdiff.mp (hTB hiT)).2 hiC
    have hUcard : U.card = r := by
      rw [Finset.card_union_of_disjoint hdis, hT]
      omega
    refine ⟨U, hUcard, Or.inl (Finset.subset_union_left), ?_⟩
    intro i hi j hj hiC hjC
    have hiT : i ∈ T := (Finset.mem_union.mp hi).resolve_left hiC
    have hjT : j ∉ T := fun hjT => hj (Finset.mem_union.mpr (Or.inr hjT))
    exact horder i hiT j (by simp [B, hjC]) hjT

theorem coin_options_ef {A : Type*} (h : A → ℝ) (upper : A → Prop)
    [DecidablePred upper] {h₀ : ℝ}
    (hh : ∀ i, 0 < h i) (hh₀ : 0 < h₀)
    (hupper : ∀ i, upper i → h i ≤ h₀)
    (hlower : ∀ i, ¬upper i → h₀ ≤ h i) :
    ∀ i j, (if upper j then 1 / h i - 1 / h₀ else 0) ≤
      (if upper i then 1 / h i - 1 / h₀ else 0) := by
  intro i j
  by_cases hi : upper i <;> by_cases hj : upper j
  · simp [hi, hj]
  · simp only [hi, hj, reduceIte]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (hh i) (hupper i hi))
  · simp only [hi, hj, reduceIte]
    exact sub_nonpos.mpr (one_div_le_one_div_of_le hh₀ (hlower i hi))
  · simp [hi, hj]

end FullSupport

end FairInventories
