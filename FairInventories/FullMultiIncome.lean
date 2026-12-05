import FairInventories.FullMultiAwards

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G]
    [DecidableEq A] [DecidableEq G]

theorem noncoin_priced_type_count (p : G → ℝ) (k : G → ℕ) (c : G) (t : ℕ)
    (hc : k c = 0) (hcard : Fintype.card G ≤ t) :
    (Finset.univ.filter (fun z => 0 < highAwardStock p k z)).card + 1 ≤ t := by
  classical
  let H := Finset.univ.filter (fun z => 0 < highAwardStock p k z)
  have hcH : c ∉ H := by
    intro hz
    have hp := (Finset.mem_filter.mp hz).2
    change 0 < (if 1 ≤ p c then k c else 0) at hp
    rw [hc] at hp
    split_ifs at hp <;> omega
  have hsub : H ⊆ Finset.univ.erase c := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨by intro he; subst z; exact hcH hz, Finset.mem_univ _⟩
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ] at hcount
  have hG : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨c⟩
  change H.card + 1 ≤ t
  omega

/-- The coin column is absent from the initial awards, leaving one full type's
residual allowance for the common batch. -/
theorem MultiAwards.initial_income_bound {a : A → G → ℝ} {h : A → ℝ}
    {k : G → ℕ} {p : G → ℝ} {winner : A} (B : MultiAwards a h k p winner)
    (c : G) (t : ℕ) (hc : k c = 0) (hcard : Fintype.card G ≤ t) :
    (∀ i, 0 ≤ B.income i) ∧ (∀ i, h i * B.income i ≤ 2 * t - 1) := by
  have hcount := noncoin_priced_type_count p k c t hc hcard
  have hcountR : ((Finset.univ.filter (fun z => 0 < highAwardStock p k z)).card : ℝ) + 1 ≤ t := by
    exact_mod_cast hcount
  constructor
  · intro i
    exact add_nonneg (B.batch.income_nonneg i) (B.common.income_nonneg i)
  · intro i
    have hbatch := B.batch_income i
    have hcommon := B.common.income_lt_one i
    change h i * (B.batch.income i + B.common.income i) ≤ 2 * t - 1
    nlinarith

/-- Initial priced/common awards and all remainder purchases fit the common
residual budget used by both class-settlement constructions. -/
theorem MultiAwards.total_income_bound {a : A → G → ℝ} {h : A → ℝ}
    {k : G → ℕ} {p : G → ℝ} {winner : A} (B : MultiAwards a h k p winner)
    (c : G) (t : ℕ) (m : ℝ) (releaseIncome : A → ℝ)
    (hc : k c = 0) (hcard : Fintype.card G ≤ t) (ht : 1 ≤ t) (hm1 : m ≤ 1)
    (hr0 : ∀ i, 0 ≤ releaseIncome i)
    (hr : ∀ i, h i * releaseIncome i ≤ t * (1 + delta t m)) :
    ∀ i, 0 ≤ B.income i + releaseIncome i ∧
      h i * (B.income i + releaseIncome i) ≤ residualBound t := by
  have hi := B.initial_income_bound c t hc hcard
  have hδ := scaled_delta (m := m) ht
  intro i
  refine ⟨add_nonneg (hi.1 i) (hr0 i), ?_⟩
  dsimp only [residualBound]
  nlinarith [hi.2 i, hr i]

end FairInventories.FullSupport
