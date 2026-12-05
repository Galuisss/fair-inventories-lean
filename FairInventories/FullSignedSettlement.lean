import FairInventories.FullSettlement

namespace FairInventories

namespace FullSupport

noncomputable def signedBid (d : ℝ) : ℤ := if 0 < d then 2 else if d < 0 then -2 else 0

theorem signedBid_bounds (d : ℝ) : -2 ≤ signedBid d ∧ signedBid d ≤ 2 := by
  unfold signedBid
  split_ifs <;> norm_num

theorem signedBid_utility (d : ℝ) : d * (signedBid d : ℝ) = 2 * |d| := by
  unfold signedBid
  split_ifs with hp hn
  · rw [abs_of_pos hp]
    norm_num
    ring
  · rw [abs_of_neg hn]
    norm_num
    ring
  · have hd : d = 0 := by linarith
    simp [hd]

theorem signedBid_optimal (d e : ℝ) : d * (signedBid e : ℝ) ≤ 2 * |d| := by
  obtain ⟨hlo, hhi⟩ := signedBid_bounds e
  have hlo' : (-2 : ℝ) ≤ signedBid e := by exact_mod_cast hlo
  have hhi' : (signedBid e : ℝ) ≤ 2 := by exact_mod_cast hhi
  by_cases hd : 0 ≤ d
  · rw [abs_of_nonneg hd]
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge hd)]
    nlinarith

noncomputable def baseGap {A Z : Type*} [Fintype Z]
    (d : A → Z → ℝ) (low : A → Prop) [DecidablePred low] (i j : A) : ℝ :=
  ∑ z, d i z * ((if low j then (signedBid (d j z) : ℝ) else 0) -
    (if low i then (signedBid (d i z) : ℝ) else 0))

noncomputable def deviation {A Z : Type*} [Fintype Z] (d : A → Z → ℝ) (i : A) : ℝ :=
  ∑ z, |d i z|

theorem deviation_nonneg {A Z : Type*} [Fintype Z] (d : A → Z → ℝ) (i : A) :
    0 ≤ deviation d i := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem baseGap_low_low {A Z : Type*} [Fintype Z]
    (d : A → Z → ℝ) (low : A → Prop) [DecidablePred low] {i j : A}
    (hi : low i) (hj : low j) : baseGap d low i j ≤ 0 := by
  unfold baseGap
  simp only [hi, hj, reduceIte]
  exact Finset.sum_nonpos fun z _ => by
    have h := signedBid_optimal (d i z) (d j z)
    have heq := signedBid_utility (d i z)
    nlinarith

theorem baseGap_low_high {A Z : Type*} [Fintype Z]
    (d : A → Z → ℝ) (low : A → Prop) [DecidablePred low] {i j : A}
    (hi : low i) (hj : ¬low j) : baseGap d low i j = -2 * deviation d i := by
  unfold baseGap deviation
  simp only [hi, hj, reduceIte, zero_sub, mul_neg, signedBid_utility]
  simp [Finset.mul_sum]

theorem baseGap_high_low {A Z : Type*} [Fintype Z]
    (d : A → Z → ℝ) (low : A → Prop) [DecidablePred low] {i j : A}
    (hi : ¬low i) (hj : low j) : baseGap d low i j ≤ 2 * deviation d i := by
  unfold baseGap deviation
  simp only [hi, hj, reduceIte, sub_zero]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => signedBid_optimal (d i z) (d j z)

theorem baseGap_high_high {A Z : Type*} [Fintype Z]
    (d : A → Z → ℝ) (low : A → Prop) [DecidablePred low] {i j : A}
    (hi : ¬low i) (hj : ¬low j) : baseGap d low i j = 0 := by
  simp [baseGap, hi, hj]

noncomputable def binaryGap {A Z : Type*} [Fintype Z]
    (d r : A → Z → ℝ) (i j : A) : ℝ := ∑ z, d i z * (r j z - r i z)

theorem binaryGap_le {A Z : Type*} [Fintype Z]
    (d r : A → Z → ℝ) (hr : ∀ i z, 0 ≤ r i z ∧ r i z ≤ 1) (i j : A) :
    binaryGap d r i j ≤ deviation d i := by
  apply Finset.sum_le_sum
  intro z _
  obtain ⟨hri0, hri1⟩ := hr i z
  obtain ⟨hrj0, hrj1⟩ := hr j z
  by_cases hd : 0 ≤ d i z
  · rw [abs_of_nonneg hd]
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge hd)]
    nlinarith

theorem settlement_gap_cases {A Z : Type*} [Fintype Z]
    (d r : A → Z → ℝ) (low : A → Prop) [DecidablePred low]
    (score charge ε : A → ℝ)
    (hr : ∀ i z, 0 ≤ r i z ∧ r i z ≤ 1)
    (hcharge : ∀ i, 0 ≤ charge i)
    (hpriced : ∀ i j, low i → low j →
      binaryGap d r i j ≤ charge j - charge i + ε i)
    (hcross : ∀ i j, low i → ¬low j → charge i + binaryGap d r i j ≤ deviation d i)
    (i j : A) :
    score j - score i + baseGap d low i j + binaryGap d r i j ≤
      if low i then
        if low j then (score j + charge j) - (score i + charge i) + ε i
        else score j - (score i + charge i) - deviation d i
      else
        if low j then (score j + charge j) - score i + 3 * deviation d i
        else score j - score i + deviation d i := by
  have hbinary := binaryGap_le d r hr i j
  by_cases hi : low i <;> by_cases hj : low j
  · simp only [hi, hj, reduceIte]
    have hbase := baseGap_low_low d low hi hj
    linarith [hpriced i j hi hj]
  · simp only [hi, hj, reduceIte]
    rw [baseGap_low_high d low hi hj]
    linarith [hcross i j hi hj]
  · simp only [hi, hj, reduceIte]
    have hbase := baseGap_high_low d low hi hj
    linarith [hcharge j]
  · simp only [hi, hj, reduceIte]
    rw [baseGap_high_high d low hi hj]
    linarith

end FullSupport

end FairInventories
