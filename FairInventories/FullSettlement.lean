import FairInventories.FullBudget

namespace FairInventories

namespace FullSupport

theorem settlement_general_bounds {e E ε : ℝ}
    (_he : 0 ≤ e) (heE : e ≤ E) (hE : E ≤ 1 / 64) (hε : ε ≤ e) :
    1 / 4 + E + ε ≤ 1 - e ∧ E + 3 * e ≤ 1 - e ∧ 3 / 4 + e ≤ 1 - e := by
  constructor
  · linarith
  constructor <;> linarith

theorem settlement_inserted_bounds {e E p : ℝ}
    (he : 0 ≤ e) (heE : e ≤ E) (hE : E ≤ 1 / 64) :
    p - e ≤ p ∧ p - 1 / 4 + E + 3 * e ≤ p ∧ p - 1 / 4 + e ≤ p := by
  constructor
  · linarith
  constructor <;> linarith

theorem protected_comparison {e lead gap : ℝ} (he : e ≤ 1 / 64)
    (hlead : 1 / 4 < lead) (hgap : gap ≤ -lead + 2 * e) : gap < 0 := by
  linarith

theorem protected_export_balance {C Z : Type*} [Fintype C] [Fintype Z]
    (q : C → ℤ) (trade : C → Z → ℤ) (r : Z → ℤ) (H v : ℤ)
    (hq : ∑ i, q i = Fintype.card C * H - v)
    (htrade : ∀ z, ∑ i, trade i z = -r z) :
    Finset.univ.sum (fun i : C => q i - Finset.univ.sum (fun z : Z => trade i z) +
      (v - ∑ z, r z) / (Fintype.card C : ℤ)) +
      (v - ∑ z, r z) % (Fintype.card C : ℤ) = Fintype.card C * H := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_comm, hq]
  simp_rw [htrade]
  rw [Finset.sum_neg_distrib]
  have hdiv := Int.ediv_mul_add_emod (v - ∑ z, r z) (Fintype.card C : ℤ)
  linarith

theorem protected_export_bounds {Z : Type*} [Fintype Z] {s v : ℤ} (r : Z → ℤ)
    (hs : 0 < s) (hv : 0 ≤ v ∧ v < s) (hr : ∀ z, 0 ≤ r z ∧ r z < s) :
    -(Fintype.card Z : ℤ) ≤ (v - ∑ z, r z) / s ∧
      (v - ∑ z, r z) / s ≤ 0 ∧
      0 ≤ (v - ∑ z, r z) % s ∧ (v - ∑ z, r z) % s < s := by
  have hsum0 : 0 ≤ ∑ z, r z := Finset.sum_nonneg fun z _ => (hr z).1
  have hsum : (∑ z, r z) ≤ (Fintype.card Z : ℤ) * s := by
    calc
      _ ≤ ∑ _z : Z, s := Finset.sum_le_sum fun z _ => (hr z).2.le
      _ = _ := by simp
  have hrem0 := Int.emod_nonneg (v - ∑ z, r z) (ne_of_gt hs)
  have hremlt := Int.emod_lt_of_pos (v - ∑ z, r z) hs
  have hdiv := Int.ediv_mul_add_emod (v - ∑ z, r z) s
  refine ⟨?_, ?_, hrem0, hremlt⟩
  · apply (Int.le_ediv_iff_mul_le hs).2
    linarith
  · by_contra hpos
    have hq : 1 ≤ (v - ∑ z, r z) / s := by omega
    have hprod := mul_le_mul_of_nonneg_left hq hs.le
    nlinarith

theorem free_coin_balance {A : Type*} [Fintype A]
    (d u : A → ℤ) (K X r : ℤ)
    (haccount : K + ∑ i, d i = Fintype.card A * X + r)
    (hu : ∑ i, u i = r) : ∑ i, (X + u i - d i) = K := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  linarith

theorem free_coin_nonneg {A : Type*} (d u : A → ℤ) (X : ℤ)
    (hd : ∀ i, d i ≤ X) (hu : ∀ i, 0 ≤ u i) : ∀ i, 0 ≤ X + u i - d i := by
  intro i
  linarith [hd i, hu i]

theorem free_coin_nat_balance {A : Type*} [Fintype A]
    (d u : A → ℤ) (K : ℕ) (X r : ℤ)
    (haccount : (K : ℤ) + ∑ i, d i = Fintype.card A * X + r)
    (hu : ∑ i, u i = r) (hd : ∀ i, d i ≤ X) (hu0 : ∀ i, 0 ≤ u i) :
    ∑ i, (X + u i - d i).toNat = K := by
  have hnonneg := free_coin_nonneg d u X hd hu0
  have hbalance := free_coin_balance d u K X r haccount hu
  apply Int.ofNat_inj.mp
  push_cast
  simpa only [Int.toNat_of_nonneg (hnonneg _)] using hbalance

theorem reserve_payment_nonneg {Z : Type*} [Fintype Z]
    {t : ℕ} {m : ℝ} (q shift : ℤ) (trade : Z → ℤ)
    (hcard : Fintype.card Z ≤ t)
    (hq : |(q : ℝ) - reserve t m| ≤ (residualBound t + 1) / m + 2)
    (htrade : ∀ z, trade z ≤ 5) (hshift : -(t : ℤ) - 1 ≤ shift) :
    0 ≤ q - (∑ z, trade z) + shift := by
  have hsum : (∑ z, trade z) ≤ 5 * (t : ℤ) := by
    calc
      _ ≤ ∑ _z : Z, (5 : ℤ) := Finset.sum_le_sum fun z _ => htrade z
      _ = 5 * (Fintype.card Z : ℤ) := by simp [mul_comm]
      _ ≤ 5 * t := by exact_mod_cast Nat.mul_le_mul_left 5 hcard
  have hsumR : (∑ z, (trade z : ℝ)) ≤ 5 * (t : ℝ) := by exact_mod_cast hsum
  have hshiftR : -(t : ℝ) - 1 ≤ shift := by exact_mod_cast hshift
  have hreserve : (residualBound t + 1) / m + 10 * t + 8 ≤ (reserve t m : ℝ) := by
    have hceil := Nat.le_ceil ((residualBound t + 1) / m)
    unfold reserve
    push_cast
    linarith
  have hqr := (abs_le.mp hq).1
  have hpos : (0 : ℝ) ≤ (q : ℝ) - (∑ z, (trade z : ℝ)) + shift := by linarith
  exact_mod_cast hpos

theorem fund_coin_accounts {A : Type*} [Fintype A] [Nonempty A]
    (face extra : A → ℤ) (K lower upper : ℤ)
    (hface : ∀ i, 0 ≤ face i) (hextra : ∀ i, lower ≤ extra i ∧ extra i ≤ upper)
    (hK : ((Fintype.card A : ℤ) - 1) * (∑ i, face i) +
      Fintype.card A * (upper - lower) ≤ K) :
    ∀ i, face i + extra i ≤
      (K + ∑ j, (face j + extra j)) / (Fintype.card A : ℤ) := by
  have hn : (0 : ℤ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hsum : (Fintype.card A : ℤ) * lower ≤ ∑ j, extra j := by
    calc
      _ = ∑ _j : A, lower := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => (hextra j).1
  intro i
  have hfacei : face i ≤ ∑ j, face j :=
    Finset.single_le_sum (fun j _ => hface j) (Finset.mem_univ i)
  have hfacein := mul_le_mul_of_nonneg_left hfacei hn.le
  have hextrai := mul_le_mul_of_nonneg_left (hextra i).2 hn.le
  apply (Int.le_ediv_iff_mul_le hn).2
  rw [Finset.sum_add_distrib]
  nlinarith

end FullSupport

end FairInventories
