import FairInventories.FullRounding

namespace FairInventories

namespace FullSupport

noncomputable def averageCeil {C : Type*} [Fintype C] (s : C → ℤ) : ℤ :=
  ⌈(∑ i, (s i : ℝ)) / Fintype.card C⌉

theorem averageCeil_bounds {C : Type*} [Fintype C] [Nonempty C]
    (s : C → ℤ) (hs : ∀ i, -2 ≤ s i ∧ s i ≤ 2) :
    -2 ≤ averageCeil s ∧ averageCeil s ≤ 2 ∧
      0 ≤ (Fintype.card C : ℤ) * averageCeil s - ∑ i, s i ∧
      (Fintype.card C : ℤ) * averageCeil s - ∑ i, s i < Fintype.card C := by
  have hn : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hsumlo : -(Fintype.card C : ℝ) * 2 ≤ ∑ i, (s i : ℝ) := by
    calc
      _ = ∑ _i : C, (-2 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by exact_mod_cast (hs i).1
  have hsumhi : (∑ i, (s i : ℝ)) ≤ Fintype.card C * 2 := by
    calc
      _ ≤ ∑ _i : C, (2 : ℝ) := Finset.sum_le_sum fun i _ => by exact_mod_cast (hs i).2
      _ = _ := by simp
  have hceil := Int.le_ceil ((∑ i, (s i : ℝ)) / Fintype.card C)
  have hceilhi := Int.ceil_lt_add_one ((∑ i, (s i : ℝ)) / Fintype.card C)
  have hceil' : (∑ i, (s i : ℝ)) ≤ Fintype.card C * (averageCeil s : ℝ) := by
    have h := (div_le_iff₀ hn).mp hceil
    simpa only [averageCeil, mul_comm] using h
  have hceilhi' : Fintype.card C * (averageCeil s : ℝ) <
      (∑ i, (s i : ℝ)) + Fintype.card C := by
    have h := mul_lt_mul_of_pos_left hceilhi hn
    dsimp [averageCeil]
    field_simp at h
    nlinarith
  have hlo : (-2 : ℝ) ≤ averageCeil s := by nlinarith
  have hhi : averageCeil s ≤ 2 := by
    apply Int.ceil_le.mpr
    apply (div_le_iff₀ hn).2
    simpa [mul_comm] using hsumhi
  refine ⟨by exact_mod_cast hlo, hhi, ?_, ?_⟩
  · exact_mod_cast (sub_nonneg.mpr hceil')
  · exact_mod_cast (show Fintype.card C * (averageCeil s : ℝ) -
      (∑ i, (s i : ℝ)) < Fintype.card C by linarith)

theorem closed_trade_rounding {C : Type*} [Fintype C] [Nonempty C]
    (s : C → ℤ) (hs : ∀ i, -2 ≤ s i ∧ s i ≤ 2) :
    ∃ (c : ℤ) (r : C → ℤ),
      (-2 ≤ c ∧ c ≤ 2) ∧ (∀ i, r i = 0 ∨ r i = 1) ∧
      (∑ i, (s i - c + r i)) = 0 ∧ ∀ i, |s i - c + r i| ≤ 5 := by
  classical
  let c := averageCeil s
  let remainder : ℤ := Fintype.card C * c - ∑ i, s i
  obtain ⟨hc0, hc1, hr0, hr1⟩ := averageCeil_bounds s hs
  have hrem0 : 0 ≤ remainder := hr0
  have hrem1 : remainder < Fintype.card C := hr1
  have hrcast : (remainder.toNat : ℤ) = remainder := Int.toNat_of_nonneg hrem0
  have hrcard : remainder.toNat ≤ Fintype.card C := by
    exact_mod_cast (show (remainder.toNat : ℤ) ≤ Fintype.card C by rw [hrcast]; exact hrem1.le)
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset C)) (n := remainder.toNat)
    (by simpa only [Finset.card_univ] using hrcard)
  let r (i : C) : ℤ := if i ∈ S then 1 else 0
  have hrsum : (∑ i, r i) = remainder := by
    calc
      _ = (S.card : ℤ) := by simp [r]
      _ = remainder := by rw [hS, hrcast]
  refine ⟨c, r, ⟨hc0, hc1⟩, ?_, ?_, ?_⟩
  · intro i
    dsimp [r]
    split_ifs <;> omega
  · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hrsum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [remainder]
    ring
  · intro i
    have hi := hs i
    have hc0' : -2 ≤ c := hc0
    have hc1' : c ≤ 2 := hc1
    apply abs_le.mpr
    dsimp [r]
    split_ifs <;> constructor <;> omega

end FullSupport

end FairInventories
