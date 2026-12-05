import FairInventories.Basic

namespace FairInventories

namespace FullSupport

noncomputable def delta (t : ℕ) (m : ℝ) : ℝ := m / (128 * t)

def residualBound (t : ℕ) : ℝ := 3 * t

noncomputable def reserve (t : ℕ) (m : ℝ) : ℕ :=
  ⌈(residualBound t + 1) / m⌉₊ + 10 * t + 8

noncomputable def slope (t : ℕ) (m : ℝ) : ℝ :=
  2 * (residualBound t + 1) / m + 24 * t + 6

noncomputable def chargeError (t : ℕ) (m : ℝ) : ℝ :=
  1 + delta t m * (residualBound t / m + t + 1)

noncomputable def separation (t : ℕ) (m : ℝ) : ℝ :=
  16 + 2 * chargeError t m + t * delta t m * (1 + (1 + delta t m) / m) +
    2 * delta t m * residualBound t / m

theorem delta_pos {t : ℕ} {m : ℝ} (ht : 1 ≤ t) (hm : 0 < m) :
    0 < delta t m := by
  unfold delta
  positivity

theorem delta_le {t : ℕ} {m : ℝ} (ht : 1 ≤ t) (hm : m ≤ 1) :
    delta t m ≤ 1 / 128 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [delta, div_le_iff₀ (by positivity)]
  nlinarith

theorem scaled_delta {t : ℕ} {m : ℝ} (ht : 1 ≤ t) :
    (t : ℝ) * delta t m = m / 128 := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  unfold delta
  field_simp

theorem inverse_cost {t : ℕ} {m : ℝ} (ht : 1 ≤ t) (hm : 0 < m) :
    delta t m * residualBound t / m = 3 / 128 := by
  rw [residualBound]
  have h := scaled_delta (m := m) ht
  field_simp
  nlinarith

theorem chargeError_le {t : ℕ} {m : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) :
    chargeError t m ≤ 2 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hd : delta t m ≤ 1 / 128 := delta_le ht hm1
  have hdm : delta t m * (residualBound t / m) = 3 / 128 := by
    rw [← mul_div_assoc]
    exact inverse_cost ht hm
  have hdt := scaled_delta (m := m) ht
  unfold chargeError
  rw [mul_add, mul_add, hdm]
  nlinarith

theorem separation_le {t : ℕ} {m : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) :
    separation t m ≤ 21 := by
  have hd : delta t m ≤ 1 / 128 := delta_le ht hm1
  have hD : chargeError t m ≤ 2 := chargeError_le ht hm hm1
  have hdt := scaled_delta (m := m) ht
  have hi := inverse_cost ht hm
  have hterm : (t : ℝ) * delta t m * (1 + (1 + delta t m) / m) ≤ 3 / 128 := by
    rw [hdt]
    have heq : m / 128 * (1 + (1 + delta t m) / m) =
        (m + 1 + delta t m) / 128 := by field_simp; ring
    rw [heq]
    linarith
  unfold separation
  have hi' : 2 * delta t m * residualBound t / m = 6 / 128 := by
    calc
      _ = 2 * (delta t m * residualBound t / m) := by ring
      _ = 6 / 128 := by rw [hi]; norm_num
  rw [hi']
  linarith

theorem slope_le {t : ℕ} {m : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) :
    slope t m ≤ 38 * t / m := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [slope, residualBound]
  apply (le_div_iff₀ hm).2
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ t by positivity)]

theorem reserve_le {t : ℕ} {m : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) :
    (reserve t m : ℝ) ≤ 23 * t / m := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (residualBound t + 1) / m by
    unfold residualBound; positivity)
  unfold reserve
  push_cast
  rw [residualBound]
  apply (le_div_iff₀ hm).2
  have hc' := (mul_lt_mul_iff_left₀ hm).2 hc
  rw [residualBound] at hc'
  field_simp at hc'
  nlinarith [mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ t by positivity)]

theorem separation_coefficient {t : ℕ} {m e : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (he : 0 ≤ e) :
    11 + 2 * chargeError t m + 2 * delta t m * residualBound t / m +
      t * delta t m * (1 + (1 + delta t m) / m) +
      (residualBound t / m + t + (residualBound t + 1) / m + t + 3 +
        20 * t) * e < separation t m + slope t m * e := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hinv : 0 < (1 : ℝ) / m := one_div_pos.mpr hm
  unfold separation slope
  have heq : 2 * (residualBound t + 1) / m + 24 * t + 6 -
      (residualBound t / m + t + (residualBound t + 1) / m + t + 3 +
        20 * t) = 1 / m + 2 * t + 3 := by ring
  have hprod : 0 ≤ (1 / m + 2 * (t : ℝ) + 3) * e := by positivity
  nlinarith

noncomputable def columnBudget (n : ℕ) (R K : ℕ) (p : ℝ) : ℝ :=
  max (((n : ℝ) - 1) * ((R : ℝ) - 1) * p)
    ((K : ℝ) + ((n : ℝ) - 1) ^ 2 * p)

noncomputable def budget {G : Type*} [Fintype G] [DecidableEq G]
    (n t : ℕ) (m P : ℝ) (c : G) (R K : G → ℕ) (p : G → ℝ) : ℕ :=
  n * (reserve t m + ⌈2 * residualBound t + 2 * t + 4 + t * P⌉₊) +
    ⌈∑ z ∈ Finset.univ.erase c, columnBudget n (R z) (K z) (p z)⌉₊

theorem columnBudget_nonneg {n R K : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ columnBudget n R K p := by
  apply le_trans ?_ (le_max_right _ _)
  positivity

theorem columnBudget_le {n t R K : ℕ} {m P p : ℝ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1)
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hpP : p ≤ P)
    (hR : (R : ℝ) ≤ 13000 * (n : ℝ) ^ 2 * t / m)
    (hK : (K : ℝ) ≤ 13000 * (n : ℝ) ^ 2 * t * P / m) :
    columnBudget n R K p ≤ 13001 * (n : ℝ) ^ 3 * t * P / m := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hbase : (n : ℝ) ^ 2 * P ≤ (n : ℝ) ^ 3 * t * P / m := by
    apply (le_div_iff₀ hm).2
    calc
      (n : ℝ) ^ 2 * P * m ≤ (n : ℝ) ^ 2 * P * 1 := by gcongr
      _ ≤ (n : ℝ) ^ 3 * t * P := by simpa [mul_assoc] using
        (show (n : ℝ) ^ 2 * P ≤ (n : ℝ) ^ 3 * t * P by gcongr; nlinarith)
  unfold columnBudget
  apply max_le
  · calc
      ((n : ℝ) - 1) * ((R : ℝ) - 1) * p ≤ ((n : ℝ) - 1) * R * p := by
        gcongr; linarith
      _ ≤ (n : ℝ) * R * P := by gcongr; linarith
      _ ≤ (n : ℝ) * (13000 * (n : ℝ) ^ 2 * t / m) * P := by gcongr
      _ = 13000 * (n : ℝ) ^ 3 * t * P / m := by ring
      _ ≤ 13001 * (n : ℝ) ^ 3 * t * P / m := by gcongr; norm_num
  · have htail : ((n : ℝ) - 1) ^ 2 * p ≤ (n : ℝ) ^ 2 * P := by
      gcongr; nlinarith
    have hK' : (K : ℝ) ≤ 13000 * (n : ℝ) ^ 3 * t * P / m := by
      calc
        _ ≤ 13000 * (n : ℝ) ^ 2 * t * P / m := hK
        _ ≤ 13000 * (n : ℝ) ^ 3 * t * P / m := by gcongr
    ring_nf at hbase hK' ⊢
    linarith

theorem budget_le {G : Type*} [Fintype G] [DecidableEq G]
    {n t : ℕ} {m P : ℝ} (c : G) (R K : G → ℕ) (p : G → ℝ)
    (hn : 1 ≤ n) (ht : 1 ≤ t) (hcard : Fintype.card G ≤ t)
    (hm : 0 < m) (hm1 : m ≤ 1) (hP : 1 ≤ P)
    (hp : ∀ z, 0 ≤ p z ∧ p z ≤ P)
    (hR : ∀ z, (R z : ℝ) ≤ 13000 * (n : ℝ) ^ 2 * t / m)
    (hK : ∀ z, (K z : ℝ) ≤ 13000 * (n : ℝ) ^ 2 * t * P / m) :
    (budget n t m P c R K p : ℝ) ≤ 14000 * (n : ℝ) ^ 3 * t ^ 2 * P / m := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hn13 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have ht12 : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
  have hP0 : 0 < P := by linarith
  have htm : (t : ℝ) / m ≤ t * P / m := by gcongr; nlinarith
  have htP : (t : ℝ) ≤ t * P / m := by
    apply (le_div_iff₀ hm).2
    gcongr
    exact hm1.trans hP
  have hTPm : (t : ℝ) * P ≤ t * P / m := by
    apply (le_div_iff₀ hm).2
    simpa using mul_le_mul_of_nonneg_left hm1 (show 0 ≤ (t : ℝ) * P by positivity)
  have hhead : (reserve t m : ℝ) + ⌈2 * residualBound t + 2 * t + 4 + t * P⌉₊ ≤
      37 * t * P / m := by
    have hc := Nat.ceil_lt_add_one (show
        0 ≤ 2 * residualBound t + 2 * t + 4 + t * P by
      unfold residualBound; positivity)
    have hr := reserve_le ht hm hm1
    dsimp only [residualBound] at hc ⊢
    ring_nf at hc hr htm htP hTPm ⊢
    linarith
  have hF : 1 ≤ (n : ℝ) ^ 3 * t ^ 2 * P / m := by
    apply (le_div_iff₀ hm).2
    have hnt : 1 ≤ (n : ℝ) ^ 3 * t ^ 2 * P := by
      calc
        (1 : ℝ) = 1 ^ 3 * 1 ^ 2 * 1 := by norm_num
        _ ≤ (n : ℝ) ^ 3 * t ^ 2 * P := by gcongr
    simpa using hm1.trans hnt
  have hhead' : (n : ℝ) * ((reserve t m : ℝ) +
      ⌈2 * residualBound t + 2 * t + 4 + t * P⌉₊) ≤
      37 * (n : ℝ) ^ 3 * t ^ 2 * P / m := by
    calc
      _ ≤ (n : ℝ) * (37 * t * P / m) := by gcongr
      _ = 37 * (n : ℝ) * t * P / m := by ring
      _ ≤ 37 * (n : ℝ) ^ 3 * t ^ 2 * P / m := by gcongr
  have hsum0 : 0 ≤ ∑ z ∈ Finset.univ.erase c, columnBudget n (R z) (K z) (p z) := by
    exact Finset.sum_nonneg fun z _ => columnBudget_nonneg (hp z).1
  have hsum : (∑ z ∈ Finset.univ.erase c, columnBudget n (R z) (K z) (p z)) ≤
      13001 * (n : ℝ) ^ 3 * t ^ 2 * P / m := by
    calc
      _ ≤ ∑ _z ∈ Finset.univ.erase c, 13001 * (n : ℝ) ^ 3 * t * P / m := by
        exact Finset.sum_le_sum fun z _ =>
          columnBudget_le hn ht hm hm1 hP (hp z).1 (hp z).2 (hR z) (hK z)
      _ = ((Finset.univ.erase c).card : ℝ) *
          (13001 * (n : ℝ) ^ 3 * t * P / m) := by simp
      _ ≤ (t : ℝ) * (13001 * (n : ℝ) ^ 3 * t * P / m) := by
        gcongr
        exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := c)).trans hcard
      _ = 13001 * (n : ℝ) ^ 3 * t ^ 2 * P / m := by ring
  have hc := Nat.ceil_lt_add_one hsum0
  unfold budget
  push_cast
  ring_nf at hhead' hsum hc hF ⊢
  linarith

end FullSupport

end FairInventories
