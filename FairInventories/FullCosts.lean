import FairInventories.FullTransfers

namespace FairInventories

namespace FullSupport

def zeroBonus (t : ℕ) : ℕ := 3 * t + 1

noncomputable def stockCost {D : Type*} [Fintype D]
    (n t : ℕ) (m u : ℝ) (q high : D → ℕ) (positive : ℕ) : ℕ :=
  (∑ d, high d * q d) + positive * (n + ⌈2 * (zeroBonus t : ℝ) / u⌉₊) +
    positive * (10 + reserve t m)

noncomputable def coinCost {D : Type*} [Fintype D]
    (t : ℕ) (q low : D → ℕ) (midpoint : D → ℝ) (zeroCount : ℕ) : ℕ :=
  (∑ d, low d * ⌈(q d : ℝ) * midpoint d⌉₊) + zeroCount * zeroBonus t

theorem zeroBonus_le {t : ℕ} (ht : 1 ≤ t) : (zeroBonus t : ℝ) ≤ 4 * t := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  unfold zeroBonus
  push_cast
  linarith

theorem stockCost_le {D : Type*} [Fintype D]
    {n t : ℕ} {m u : ℝ} (q high : D → ℕ) (positive : ℕ)
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) (hu : m ≤ u)
    (hhigh : ∀ d, high d ≤ n) (hpositive : positive ≤ n)
    (hQ : (∑ d, (q d : ℝ)) ≤ 12593 * n * t / m) :
    (stockCost n t m u q high positive : ℝ) ≤ 13000 * (n : ℝ) ^ 2 * t / m := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hu0 := hm.trans_le hu
  have hpos : (positive : ℝ) ≤ n := by exact_mod_cast hpositive
  have hR := reserve_le ht hm hm1
  have hJ := zeroBonus_le ht
  have hextra : (⌈2 * (zeroBonus t : ℝ) / u⌉₊ : ℝ) ≤ 8 * t / m + 1 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * (zeroBonus t : ℝ) / u by positivity)
    have hb : 2 * (zeroBonus t : ℝ) / u ≤ 8 * t / m := by
      calc
        _ ≤ (8 * (t : ℝ)) / u := div_le_div_of_nonneg_right (by linarith) hu0.le
        _ ≤ 8 * t / m := by gcongr
    linarith
  have hsum : (∑ d, (high d : ℝ) * q d) ≤ (n : ℝ) * (∑ d, (q d : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hhigh d) (Nat.cast_nonneg _)
  have htm : (1 : ℝ) ≤ t / m := by
    apply (le_div_iff₀ hm).2
    simpa using hm1.trans ht'
  have hn12 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hsmall : (n : ℝ) * t / m ≤ (n : ℝ) ^ 2 * t / m := by gcongr
  have hsmall2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * t / m := by
    calc
      _ ≤ (n : ℝ) ^ 2 * (t / m) := le_mul_of_one_le_right (by positivity) htm
      _ = _ := by ring
  have hsmall1 : (n : ℝ) ≤ (n : ℝ) ^ 2 * t / m := hn12.trans hsmall2
  have hmain : (n : ℝ) * (∑ d, (q d : ℝ)) ≤ 12593 * (n : ℝ) ^ 2 * t / m := by
    calc
      _ ≤ (n : ℝ) * (12593 * n * t / m) := by gcongr
      _ = _ := by ring
  have hterm : (positive : ℝ) * (n + (⌈2 * (zeroBonus t : ℝ) / u⌉₊ : ℝ)) ≤
      (n : ℝ) * (n + (8 * t / m + 1)) := by gcongr
  have hreserve : (positive : ℝ) * (10 + (reserve t m : ℝ)) ≤
      (n : ℝ) * (10 + 23 * t / m) := by gcongr
  unfold stockCost
  push_cast
  ring_nf at hterm hreserve hsmall hsmall2 hsmall1 hmain hsum ⊢
  linarith

theorem coinCost_le {D : Type*} [Fintype D]
    {n t : ℕ} {m P : ℝ} (q low : D → ℕ) (midpoint : D → ℝ) (zeroCount : ℕ)
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) (hP : 1 ≤ P)
    (hlow : ∀ d, low d ≤ n) (hzero : zeroCount ≤ n) (hcard : Fintype.card D ≤ n)
    (hmid : ∀ d, 0 ≤ midpoint d ∧ midpoint d ≤ P)
    (hQ : (∑ d, (q d : ℝ)) ≤ 12593 * n * t / m) :
    (coinCost t q low midpoint zeroCount : ℝ) ≤ 13000 * (n : ℝ) ^ 2 * t * P / m := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hP0 : 0 < P := by linarith
  have hz : (zeroCount : ℝ) ≤ n := by exact_mod_cast hzero
  have hcard' : (Fintype.card D : ℝ) ≤ n := by exact_mod_cast hcard
  have hJ := zeroBonus_le ht
  have hcharge (d : D) : (⌈(q d : ℝ) * midpoint d⌉₊ : ℝ) ≤ (q d : ℝ) * P + 1 := by
    have hc := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg (q d) : (0 : ℝ) ≤ q d) (hmid d).1)
    have hb := mul_le_mul_of_nonneg_left (hmid d).2 (Nat.cast_nonneg (q d) : (0 : ℝ) ≤ q d)
    linarith
  have hsum : (∑ d, (low d : ℝ) * (⌈(q d : ℝ) * midpoint d⌉₊ : ℝ)) ≤
      (n : ℝ) * (P * (∑ d, (q d : ℝ)) + Fintype.card D) := by
    calc
      _ ≤ ∑ d, (n : ℝ) * ((q d : ℝ) * P + 1) := by
        apply Finset.sum_le_sum
        intro d _
        gcongr
        exact_mod_cast hlow d
        exact hcharge d
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_comm]
  have hsum' : (n : ℝ) * (P * (∑ d, (q d : ℝ)) + Fintype.card D) ≤
      (n : ℝ) * (P * (12593 * n * t / m) + n) := by gcongr
  have hzero' : (zeroCount : ℝ) * zeroBonus t ≤ (n : ℝ) * (4 * t) := by gcongr
  have htmP : (1 : ℝ) ≤ t * P / m := by
    apply (le_div_iff₀ hm).2
    simp only [one_mul]
    calc
      m ≤ 1 := hm1
      _ ≤ (t : ℝ) * P := by nlinarith
  have hn12 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hsmall2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * t * P / m := by
    calc
      _ ≤ (n : ℝ) ^ 2 * (t * P / m) := le_mul_of_one_le_right (by positivity) htmP
      _ = _ := by ring
  have htP : (t : ℝ) ≤ t * P / m := by
    apply (le_div_iff₀ hm).2
    gcongr
    exact hm1.trans hP
  have hsmall : (n : ℝ) * t ≤ (n : ℝ) ^ 2 * t * P / m := by
    calc
      _ ≤ (n : ℝ) ^ 2 * (t * P / m) := by gcongr
      _ = _ := by ring
  unfold coinCost
  push_cast
  ring_nf at hsum hsum' hzero' hsmall2 hsmall ⊢
  linarith

end FullSupport

end FairInventories
