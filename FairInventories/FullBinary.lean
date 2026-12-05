import FairInventories.FullRounding
import FairInventories.FullSignedSettlement

namespace FairInventories

namespace FullSupport

theorem binary_awards {A : Type*} [Fintype A] [DecidableEq A]
    (d : A → ℝ) (I : Finset A) (hI : I.Nonempty) {E : ℝ}
    (hd : ∀ i ∈ I, |d i| ≤ E) {r : ℕ} (hr : r ≤ Fintype.card A) :
    ∃ (S : Finset A) (π : ℝ), S.card = r ∧ |π| ≤ E ∧
      (∀ i ∈ I, ∀ j,
        (if j ∈ S then d i - π else 0) ≤ (if i ∈ S then d i - π else 0)) ∧
      (∀ i ∈ S, i ∉ I → I ⊆ S) := by
  classical
  let key (i : A) : ℝ := if i ∈ I then -d i else E + 1
  obtain ⟨S, hScard, hS⟩ := exists_lowest_subset key hr
  have hpriority : ∀ i ∈ S, i ∉ I → I ⊆ S := by
    intro j hj hjI i hi
    by_contra hiS
    have horder := hS j hj i hiS
    simp only [key, hjI, hi, reduceIte] at horder
    have hdi := (abs_le.mp (hd i hi)).1
    linarith
  by_cases hwin : (I ∩ S).Nonempty
  · obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image (I ∩ S) d hwin
    obtain ⟨hwI, hwS⟩ := Finset.mem_inter.mp hw
    refine ⟨S, d w, hScard, hd w hwI, ?_, hpriority⟩
    intro i hi j
    by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
    · simp [hiS, hjS]
    · simp only [hiS, hjS, reduceIte]
      exact sub_nonneg.mpr (hmin i (Finset.mem_inter.mpr ⟨hi, hiS⟩))
    · simp only [hiS, hjS, reduceIte]
      have horder := hS w hwS i hiS
      simp only [key, hwI, hi, reduceIte] at horder
      linarith
    · simp [hiS, hjS]
  · have hSempty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      by_cases hjI : j ∈ I
      · exact hwin ⟨j, Finset.mem_inter.mpr ⟨hjI, hj⟩⟩
      · obtain ⟨i, hi⟩ := hI
        exact hwin ⟨i, Finset.mem_inter.mpr ⟨hi, hpriority j hj hjI hi⟩⟩
    have hE : 0 ≤ E := by
      obtain ⟨i, hi⟩ := hI
      exact (abs_nonneg _).trans (hd i hi)
    refine ⟨S, 0, hScard, by simpa using hE, ?_, hpriority⟩
    intro i _ j
    simp [hSempty]

theorem binary_net_preference {A : Type*} [Fintype A] [DecidableEq A]
    (d : A → ℝ) (S : Finset A) (π : ℝ) (i j : A)
    (h : (if j ∈ S then d i - π else 0) ≤ (if i ∈ S then d i - π else 0)) :
    d i * ((if j ∈ S then (1 : ℝ) else 0) - (if i ∈ S then (1 : ℝ) else 0)) ≤
      π * ((if j ∈ S then (1 : ℝ) else 0) - (if i ∈ S then (1 : ℝ) else 0)) := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp only [hi, hj, reduceIte] at h ⊢ <;> linarith

noncomputable def binaryChosen {A Z : Type*} [DecidableEq A]
    (S : Z → Finset A) (i : A) (z : Z) : ℝ := if i ∈ S z then 1 else 0

theorem binary_difference_bound {A Z : Type*} [Fintype Z] [DecidableEq A]
    (S : Z → Finset A) (d : Z → ℝ) (i j : A) :
    (∑ z, d z * (binaryChosen S i z - binaryChosen S j z)) ≤ ∑ z, |d z| := by
  apply Finset.sum_le_sum
  intro z _
  by_cases hi : i ∈ S z <;> by_cases hj : j ∈ S z <;>
    simp only [binaryChosen, hi, hj, reduceIte, sub_self, mul_zero,
      sub_zero, zero_sub, mul_one, mul_neg] <;>
    linarith [le_abs_self (d z), neg_le_abs (d z), abs_nonneg (d z)]

theorem binary_reference_charges {A Z : Type*} [Fintype A] [Fintype Z] [DecidableEq A]
    (d : A → Z → ℝ) (S : Z → Finset A) (π : Z → ℝ) (I : Finset A) (hI : I.Nonempty)
    (hnet : ∀ z i, i ∈ I → ∀ j,
      (if j ∈ S z then d i z - π z else 0) ≤ (if i ∈ S z then d i z - π z else 0)) :
    ∃ (charge : A → ℝ) (ref : A), ref ∈ I ∧ charge ref = 0 ∧
      (∀ i, 0 ≤ charge i) ∧
      (∀ i ∈ I, charge i ≤ ∑ z, |π z|) ∧
      (∀ i ∈ I, ∀ j ∈ I, binaryGap d (binaryChosen S) i j ≤ charge j - charge i) ∧
      (∀ i ∈ I, ∀ j, charge i + binaryGap d (binaryChosen S) i j ≤ deviation d i) := by
  classical
  let face (i : A) := ∑ z, π z * binaryChosen S i z
  obtain ⟨ref, href, hmin⟩ := Finset.exists_min_image I face hI
  let charge (i : A) := if i ∈ I then face i - face ref else 0
  have hcharge (i : A) (hi : i ∈ I) : charge i = face i - face ref := by simp [charge, hi]
  have hface (i j : A) : face i - face j =
      ∑ z, π z * (binaryChosen S i z - binaryChosen S j z) := by
    simp [face, mul_sub, Finset.sum_sub_distrib]
  have hgap (i : A) (hi : i ∈ I) (j : A) :
      binaryGap d (binaryChosen S) i j ≤ face j - face i := by
    rw [hface]
    apply Finset.sum_le_sum
    intro z _
    exact binary_net_preference (fun a => d a z) (S z) (π z) i j (hnet z i hi j)
  refine ⟨charge, ref, href, by simp [charge, href], ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ I
    · rw [hcharge i hi]
      exact sub_nonneg.mpr (hmin i hi)
    · simp [charge, hi]
  · intro i hi
    rw [hcharge i hi, hface]
    exact binary_difference_bound S π i ref
  · intro i hi j hj
    rw [hcharge i hi, hcharge j hj]
    linarith [hgap i hi j]
  · intro i hi j
    have hreference := hgap i hi ref
    have hother := binary_difference_bound S (d i) j ref
    have heq : binaryGap d (binaryChosen S) i j =
        binaryGap d (binaryChosen S) i ref +
        (∑ z, d i z * (binaryChosen S j z - binaryChosen S ref z)) := by
      unfold binaryGap
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      ring
    rw [hcharge i hi, heq]
    change (∑ z, d i z * (binaryChosen S j z - binaryChosen S ref z)) ≤ deviation d i at hother
    linarith

end FullSupport

end FairInventories
