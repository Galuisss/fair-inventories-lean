import FairInventories.FullTradeRounding
import FairInventories.FullSignedSettlement

namespace FairInventories

namespace FullSupport

theorem empty_settlement_comparison {A Z : Type*} [Fintype Z]
    (d r : A → Z → ℝ) (score : A → ℝ) (w : A)
    (hmin : ∀ i, score w ≤ score i)
    (hspan : ∀ i j, score j ≤ score i + 1)
    (he : ∀ i, deviation d i ≤ 1 / 64)
    (hr : ∀ i z, 0 ≤ r i z ∧ r i z ≤ 1) :
    ∀ i j,
      score j - score i + baseGap d (fun a => score a ≤ score w + 1 / 4) i j +
        binaryGap d r i j ≤ 1 - deviation d i := by
  classical
  intro i j
  let low (a : A) := score a ≤ score w + 1 / 4
  have hbinary := binaryGap_le d r hr i j
  have hg := settlement_gap_cases d r low score (fun _ => 0) (deviation d) hr
    (fun _ => le_rfl)
    (fun a b _ _ => by simpa using binaryGap_le d r hr a b)
    (fun a b _ _ => by simpa using binaryGap_le d r hr a b) i j
  have hei := he i
  have he0 := deviation_nonneg d i
  have hwi := hmin i
  have hwj := hmin j
  have hsj := hspan w j
  have hsi := hspan i j
  by_cases hi : low i <;> by_cases hj : low j
  · simp only [hi, hj, reduceIte, add_zero] at hg
    dsimp [low] at hi hj
    linarith
  · simp only [hi, hj, reduceIte, add_zero] at hg
    linarith
  · simp only [hi, hj, reduceIte, add_zero] at hg
    dsimp [low] at hi hj
    linarith
  · simp only [hi, hj, reduceIte, add_zero] at hg
    dsimp [low] at hi hj
    linarith

theorem closed_settlement {A Z : Type*} [Fintype A] [Nonempty A] [Fintype Z]
    (d : A → Z → ℝ) (score : A → ℝ)
    (hspan : ∀ i j, score j ≤ score i + 1)
    (he : ∀ i, deviation d i ≤ 1 / 64) :
    ∃ trade : A → Z → ℤ,
      (∀ z, ∑ i, trade i z = 0) ∧ (∀ i z, |trade i z| ≤ 5) ∧
      ∀ i j, score j - score i +
        (∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ))) ≤ 1 - deviation d i := by
  classical
  obtain ⟨w, hw⟩ := Finite.exists_min score
  let low (a : A) := score a ≤ score w + 1 / 4
  let s (z : Z) (i : A) : ℤ := if low i then signedBid (d i z) else 0
  have hs (z : Z) (i : A) : -2 ≤ s z i ∧ s z i ≤ 2 := by
    dsimp [s]
    split_ifs
    · exact signedBid_bounds _
    · norm_num
  have hcol (z : Z) := closed_trade_rounding (s z) (hs z)
  choose c r hc hr hsum hbound using hcol
  let trade (i : A) (z : Z) : ℤ := s z i - c z + r z i
  let binary (i : A) (z : Z) : ℝ := r z i
  have hbinary (i : A) (z : Z) : 0 ≤ binary i z ∧ binary i z ≤ 1 := by
    obtain h | h := hr z i <;> simp [binary, h]
  have hledger (i j : A) :
      (∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ))) =
        baseGap d low i j + binaryGap d binary i j := by
    unfold baseGap binaryGap
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [trade, binary, s]
    push_cast
    by_cases hi : low i <;> by_cases hj : low j <;> simp [hi, hj] <;> ring
  refine ⟨trade, hsum, fun i z => hbound z i, ?_⟩
  intro i j
  rw [hledger]
  have hb := empty_settlement_comparison d binary score w hw hspan he hbinary i j
  dsimp [low] at *
  linarith

theorem protected_settlement {A Z : Type*} [Fintype A] [Nonempty A] [Fintype Z]
    (d : A → Z → ℝ) (score : A → ℝ) (w : A)
    (hw : ∀ i, score w ≤ score i) (hspan : ∀ i j, score j ≤ score i + 1)
    (he : ∀ i, deviation d i ≤ 1 / 64) :
    ∃ (trade : A → Z → ℤ) (released : Z → ℤ),
      (∀ z, 0 ≤ released z ∧ released z < Fintype.card A) ∧
      (∀ z, ∑ i, trade i z = -released z) ∧ (∀ i z, |trade i z| ≤ 4) ∧
      (∀ i j, score j - score i +
        (∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ))) ≤ 1 - deviation d i) ∧
      (∀ i, score w - score i +
        (∑ z, d i z * ((trade w z : ℝ) - (trade i z : ℝ))) ≤ 0) := by
  classical
  let low (a : A) := score a ≤ score w + 1 / 4
  let s (z : Z) (i : A) : ℤ := if low i then signedBid (d i z) else 0
  have hs (z : Z) (i : A) : -2 ≤ s z i ∧ s z i ≤ 2 := by
    dsimp [s]
    split_ifs
    · exact signedBid_bounds _
    · norm_num
  let c (z : Z) := averageCeil (s z)
  let trade (i : A) (z : Z) : ℤ := s z i - c z
  let released (z : Z) : ℤ := Fintype.card A * c z - ∑ i, s z i
  have hc (z : Z) := averageCeil_bounds (s z) (hs z)
  have hledger (i j : A) :
      (∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ))) = baseGap d low i j := by
    apply Finset.sum_congr rfl
    intro z _
    dsimp [trade, s]
    push_cast
    by_cases hi : low i <;> by_cases hj : low j <;> simp [hi, hj]
    ring
  refine ⟨trade, released, (fun z => (hc z).2.2), ?_, ?_, ?_, ?_⟩
  · intro z
    simp only [trade, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [released]
    ring
  · intro i z
    obtain ⟨hc0, hc1, _⟩ := hc z
    have hc0' : -2 ≤ c z := hc0
    have hc1' : c z ≤ 2 := hc1
    have hi := hs z i
    dsimp [trade]
    apply abs_le.mpr
    constructor <;> omega
  · intro i j
    rw [hledger]
    have hb := empty_settlement_comparison d (fun _ _ => 0) score w hw hspan he
      (fun _ _ => by norm_num) i j
    simp only [binaryGap, sub_self, mul_zero, Finset.sum_const_zero, add_zero] at hb
    exact hb
  · intro i
    rw [hledger]
    have hwlow : low w := by dsimp [low]; linarith
    by_cases hi : low i
    · have hb := baseGap_low_low d low hi hwlow
      linarith [hw i]
    · have hb := baseGap_high_low d low hi hwlow
      dsimp [low] at hi
      linarith [he i]

end FullSupport

end FairInventories
