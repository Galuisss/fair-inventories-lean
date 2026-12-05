import FairInventories.FullBinary
import FairInventories.FullTradeRounding

namespace FairInventories

namespace FullSupport

theorem priced_trades {A Z : Type*} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype Z]
    (d : A → Z → ℝ) (I : Finset A) (hI : I.Nonempty) (error : Z → ℝ)
    (herror : ∀ i ∈ I, ∀ z, |d i z| ≤ error z) :
    ∃ (trade : A → Z → ℤ) (binary : A → Z → ℝ) (charge : A → ℝ),
      (∀ z, ∑ i, trade i z = 0) ∧ (∀ i z, |trade i z| ≤ 5) ∧
      (∀ i z, 0 ≤ binary i z ∧ binary i z ≤ 1) ∧
      (∀ i, 0 ≤ charge i) ∧ (∀ i ∈ I, charge i ≤ ∑ z, error z) ∧
      (∀ i ∈ I, ∀ j ∈ I, binaryGap d binary i j ≤ charge j - charge i) ∧
      (∀ i ∈ I, ∀ j, charge i + binaryGap d binary i j ≤ deviation d i) ∧
      (∀ i j, (∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ))) =
        baseGap d (fun a => a ∈ I) i j + binaryGap d binary i j) := by
  classical
  let s (z : Z) (i : A) : ℤ := if i ∈ I then signedBid (d i z) else 0
  have hs (z : Z) (i : A) : -2 ≤ s z i ∧ s z i ≤ 2 := by
    dsimp [s]
    split_ifs
    · exact signedBid_bounds _
    · norm_num
  let c (z : Z) := averageCeil (s z)
  let rem (z : Z) : ℤ := Fintype.card A * c z - ∑ i, s z i
  have hc (z : Z) := averageCeil_bounds (s z) (hs z)
  have hrem0 (z : Z) : 0 ≤ rem z := (hc z).2.2.1
  have hrem1 (z : Z) : rem z < Fintype.card A := (hc z).2.2.2
  have hrcast (z : Z) : ((rem z).toNat : ℤ) = rem z := Int.toNat_of_nonneg (hrem0 z)
  have hrcard (z : Z) : (rem z).toNat ≤ Fintype.card A := by
    exact_mod_cast (show ((rem z).toNat : ℤ) ≤ Fintype.card A by rw [hrcast]; exact (hrem1 z).le)
  have hchoices (z : Z) := binary_awards (fun i => d i z) I hI (fun i hi => herror i hi z) (hrcard z)
  choose S π hcard hπ hnet _hpriority using hchoices
  obtain ⟨charge, ref, _, _, hcharge0, hchargeBound, hpriced, hcross⟩ :=
    binary_reference_charges d S π I hI (fun z i hi j => hnet z i hi j)
  let trade (i : A) (z : Z) : ℤ := s z i - c z + if i ∈ S z then 1 else 0
  have hsum (z : Z) : (∑ i, trade i z) = 0 := by
    have hbits : (∑ i : A, if i ∈ S z then (1 : ℤ) else 0) = rem z := by
      calc
        _ = ((S z).card : ℤ) := by simp
        _ = rem z := by rw [hcard, hrcast]
    dsimp [trade]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hbits]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [rem]
    ring
  have hbound (i : A) (z : Z) : |trade i z| ≤ 5 := by
    have hsi := hs z i
    have hc0 : -2 ≤ c z := (hc z).1
    have hc1 : c z ≤ 2 := (hc z).2.1
    dsimp [trade]
    apply abs_le.mpr
    split_ifs <;> constructor <;> omega
  refine ⟨trade, binaryChosen S, charge, hsum, hbound, ?_, hcharge0, ?_, hpriced, hcross, ?_⟩
  · intro i z
    unfold binaryChosen
    split_ifs <;> norm_num
  · intro i hi
    exact (hchargeBound i hi).trans (Finset.sum_le_sum fun z _ => hπ z)
  · intro i j
    unfold baseGap binaryGap
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [trade, s, binaryChosen]
    push_cast
    split_ifs <;> ring

end FullSupport

end FairInventories
