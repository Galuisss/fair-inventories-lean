import FairInventories.FullBank

namespace FairInventories.FullSupport

theorem zeroCut_tail_margin {A G : Type*} [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c z : G) (n J r : ℕ) {u : ℝ} (hu : 0 < u)
    (hc : ∀ i, a i c = 1) (hpos : ∀ i, a i z ≠ 0 → u ≤ a i z)
    (i j : A) (hr : r ≤ n) (htarget : 0 < r → a j z = 0) :
    (if (a i z = 0 ↔ a j z = 0) then (0 : ℝ) else J) ≤
      util (a i) (zeroCut a c z n J u i) - util (a i) (zeroCut a c z n J u j) - a i z * r := by
  classical
  by_cases hi : a i z = 0 <;> by_cases hj : a j z = 0
  · rw [zeroCut_value a c z n J u hc i i, zeroCut_value a c z n J u hc i j]
    simp [hi, hj]
  · have heq := zeroCut_zero_margin a c z n J u hc i j hi hj
    simp only [hi, hj, iff_false, not_true_eq_false, reduceIte, zero_mul]
    linarith
  · have hmargin := zeroCut_positive_margin a c z n J hu hc i j (hpos i hi) hj
    have hval : 0 ≤ a i z := (hu.trans_le (hpos i hi)).le
    have hcount : (r : ℝ) ≤ n := by exact_mod_cast hr
    have hcost := mul_le_mul_of_nonneg_left hcount hval
    simp only [hi, hj, false_iff, not_true_eq_false, reduceIte]
    nlinarith
  · have hr0 : r = 0 := by by_contra hn; exact hj (htarget (Nat.pos_of_ne_zero hn))
    rw [zeroCut_value a c z n J u hc i i, zeroCut_value a c z n J u hc i j]
    simp [hi, hj, hr0]

noncomputable def zeroBank {A G : Type*} [Fintype A] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) (t : ℕ) (u : G → ℝ) (i : A) (g : G) : ℕ :=
  ∑ z ∈ S, zeroCut a c z (Fintype.card A) (zeroBonus t) (u z) i g

theorem zeroBank_value {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) (t : ℕ) (u : G → ℝ) (i j : A) :
    util (a i) (zeroBank a c S t u j) =
      ∑ z ∈ S, util (a i) (zeroCut a c z (Fintype.card A) (zeroBonus t) (u z) j) := by
  unfold util zeroBank
  simp only [Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem zeroBank_tail_protection {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]
    (a : A → G → ℝ) (c : G) (S : Finset G) (t : ℕ) (u : G → ℝ) (tail : G → ℕ)
    (hc : ∀ i, a i c = 1) (hu : ∀ z ∈ S, 0 < u z)
    (hpos : ∀ i z, z ∈ S → a i z ≠ 0 → u z ≤ a i z)
    (i j : A) (hcount : ∀ z ∈ S, tail z ≤ Fintype.card A)
    (hoff : ∀ z, z ∉ S → tail z = 0) (htarget : ∀ z, 0 < tail z → a j z = 0) :
    (if (∀ z ∈ S, a i z = 0 ↔ a j z = 0) then (0 : ℝ) else zeroBonus t) ≤
      util (a i) (zeroBank a c S t u i) - util (a i) (zeroBank a c S t u j) - util (a i) tail := by
  classical
  let gain (z : G) := util (a i) (zeroCut a c z (Fintype.card A) (zeroBonus t) (u z) i) -
    util (a i) (zeroCut a c z (Fintype.card A) (zeroBonus t) (u z) j) - a i z * tail z
  have hgain (z : G) (hz : z ∈ S) :
      (if (a i z = 0 ↔ a j z = 0) then (0 : ℝ) else zeroBonus t) ≤ gain z :=
    zeroCut_tail_margin a c z _ _ _ (hu z hz) hc (fun i hi => hpos i z hz hi) i j (hcount z hz) (htarget z)
  have hnonneg (z : G) (hz : z ∈ S) : 0 ≤ gain z := by
    have h := hgain z hz
    split_ifs at h
    · exact h
    · exact (Nat.cast_nonneg _).trans h
  have htail : util (a i) tail = ∑ z ∈ S, a i z * tail z := by
    exact (Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => by rw [hoff z hz]; simp)).symm
  have htotal : (∑ z ∈ S, gain z) = util (a i) (zeroBank a c S t u i) -
      util (a i) (zeroBank a c S t u j) - util (a i) tail := by
    rw [zeroBank_value, zeroBank_value, htail]
    simp only [gain, Finset.sum_sub_distrib]
  by_cases hs : ∀ z ∈ S, a i z = 0 ↔ a j z = 0
  · rw [ite_eq_left hs, ← htotal]
    exact Finset.sum_nonneg fun z hz => hnonneg z hz
  · rw [ite_eq_right hs, ← htotal]
    push Not at hs
    obtain ⟨z, hz, hdiff⟩ := hs
    have h := hgain z hz
    have hneq : ¬ (a i z = 0 ↔ a j z = 0) := by
      intro hij
      rcases hdiff with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · exact hj (hij.mp hi)
      · exact hi (hij.mpr hj)
    rw [ite_eq_right hneq] at h
    exact h.trans (Finset.single_le_sum (fun z hz => hnonneg z hz) hz)

end FairInventories.FullSupport
