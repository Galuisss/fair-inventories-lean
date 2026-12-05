import FairInventories.FullMultiSetup
import FairInventories.FullCashAccounts
import FairInventories.FullCoinRounding
import FairInventories.FullFaceBudget
import FairInventories.FullRemainingBudget

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq A] [DecidableEq G]

noncomputable def multiMeanIncome (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (α : A → ℝ) (C : MultiClass a c B k) : ℝ :=
  (∑ i : {i : A // multiClassOf a c B k i = C}, α i.val) /
    Fintype.card {i : A // multiClassOf a c B k i = C}

noncomputable def multiFreeCoins (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) : ℤ :=
  (k c : ℤ) - Fintype.card A * (reserve t m : ℤ) -
    ∑ z ∈ activeSet a c B.R k, (B.K z : ℤ)

structure MultiCash (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (p : G → ℝ) (U : MultiSetup a c B k p)
    (α : A → ℝ) (releaseFace : A → ℤ) (classShift : MultiClass a c B k → ℤ) where
  minAgent : MultiClass a c B k → A
  minAgent_class : ∀ C, multiClassOf a c B k (minAgent C) = C
  least_price : ∀ C i, multiClassOf a c B k i = C → U.price (minAgent C) ≤ U.price i
  charge : MultiClass a c B k → ℤ
  charge_eq : ∀ C, charge C = ⌊U.price (minAgent C) *
    (multiMeanIncome a c B k α C + classShift C)⌋
  charge_bounds : ∀ C, -(t : ℝ) - 2 < charge C ∧ (charge C : ℝ) ≤ residualBound t
  charge_error : ∀ i, |U.price i * (multiMeanIncome a c B k α (multiClassOf a c B k i) +
    classShift (multiClassOf a c B k i)) - charge (multiClassOf a c B k i)| ≤ chargeError t m
  K_nonneg : 0 ≤ multiFreeCoins a c B k
  financial : ∀ i, U.awards.face i + releaseFace i + charge (multiClassOf a c B k i) ≤
    (multiFreeCoins a c B k + ∑ j, (U.awards.face j + releaseFace j + charge (multiClassOf a c B k j))) /
      Fintype.card A
  accounts : CashAccounts (multiClassOf a c B k) U.protectedClass U.price
    (fun i => U.awards.face i + releaseFace i + charge (multiClassOf a c B k i)) (multiFreeCoins a c B k)

set_option maxHeartbeats 1400000 in
theorem exists_multi_cash (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (p : G → ℝ) (U : MultiSetup a c B k p)
    (α : A → ℝ) (releaseFace : A → ℤ) (classShift : MultiClass a c B k → ℤ)
    (ht : 1 ≤ t) (hm : 0 < m) (ha : ∀ i z, 0 ≤ a i z) (hp : ∀ z, 0 ≤ p z)
    (hzero : ∀ z, (∀ i, a i z = 0) → p z = 0) (hamax : ∀ i z, a i z ≤ p z)
    (hα : ∀ i, 0 ≤ α i ∧ U.price i * α i ≤ residualBound t)
    (hrelease : ∀ i, 0 ≤ releaseFace i ∧ (releaseFace i : ℝ) ≤ t * P)
    (hshift : ∀ C, -(t : ℤ) - 1 ≤ classShift C ∧ classShift C ≤ 0)
    (hstock : budget (Fintype.card A) t m P c B.R B.K p ≤ k c) :
    Nonempty (MultiCash a c B k p U α releaseFace classShift) := by
  classical
  let C := MultiClass a c B k
  let f : A → C := multiClassOf a c B k
  let S := activeSet a c B.R k
  let G₀ := residualBound t
  let n := Fintype.card A
  have hn : 0 < n := Fintype.card_pos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ delta t m := (delta_pos ht hm).le
  have hmins : ∀ C : C, ∃ i : {i : A // f i = C}, ∀ j : {i : A // f i = C}, U.price i ≤ U.price j :=
    fun C => Finite.exists_min (fun i : {i : A // f i = C} => U.price i.val)
  choose mins hmins using hmins
  let minAgent (C : C) : A := (mins C).val
  have hminClass (C : C) : f (minAgent C) = C := (mins C).property
  have hleast (C : C) (i : A) (hi : f i = C) : U.price (minAgent C) ≤ U.price i := hmins C ⟨i, hi⟩
  let charge (C : C) : ℤ := ⌊U.price (minAgent C) * (multiMeanIncome a c B k α C + classShift C)⌋
  have hcdata (C : C) : (-(t : ℝ) - 2 < charge C ∧ (charge C : ℝ) ≤ G₀) ∧
      ∀ i : {i : A // f i = C},
        |U.price i * (multiMeanIncome a c B k α C + classShift C) - charge C| ≤ chargeError t m := by
    have hh (i : {i : A // f i = C}) : U.price (minAgent C) ≤ U.price i ∧
        U.price i ≤ 1 ∧ |U.price i - U.price (minAgent C)| ≤ delta t m :=
      ⟨hleast C i i.property, (U.price_bounds i).2,
        U.price_span i (minAgent C) (i.property.trans (hminClass C).symm)⟩
    have hh₀ := U.price_bounds (minAgent C)
    have hhα (i : {i : A // f i = C}) : 0 ≤ α i ∧ U.price i * α i ≤ G₀ := hα i
    have hc := common_class_charge (fun i : {i : A // f i = C} => U.price i.val)
      (fun i : {i : A // f i = C} => α i.val) m G₀ (delta t m)
      (U.price (minAgent C)) (classShift C) t hm hd hh₀ hh hhα (hshift C)
    simpa only [multiMeanIncome, charge, chargeError, G₀, f] using hc
  let lower : ℤ := -(t : ℤ) - 2
  let upper : ℤ := ⌈G₀ + t * P⌉₊
  let width : ℕ := ⌈2 * G₀ + 2 * t + 4 + t * P⌉₊
  let extra (i : A) : ℤ := releaseFace i + charge (f i)
  let face := U.awards.face
  let K := multiFreeCoins a c B k
  have hface (i : A) : 0 ≤ face i := by
    exact add_nonneg (U.awards.batch.face_nonneg i) (U.awards.common.face_nonneg i)
  have hextra (i : A) : lower ≤ extra i ∧ extra i ≤ upper := by
    have hc := (hcdata (f i)).1
    have hr := hrelease i
    have hlow : (lower : ℝ) ≤ extra i := by
      dsimp [lower, extra]
      push_cast
      have hr' : (0 : ℝ) ≤ releaseFace i := by exact_mod_cast hr.1
      linarith
    have hupper : (extra i : ℝ) ≤ upper := by
      have hu : G₀ + t * P ≤ (upper : ℝ) := Nat.le_ceil _
      dsimp [extra]
      push_cast
      linarith
    exact ⟨by exact_mod_cast hlow, by exact_mod_cast hupper⟩
  have htP : 0 ≤ (t : ℝ) * P := by
    let i : A := Classical.arbitrary A
    exact (show (0 : ℝ) ≤ releaseFace i by exact_mod_cast (hrelease i).1).trans (hrelease i).2
  have hwidth : upper - lower ≤ (width : ℤ) := by
    have hu := Nat.ceil_lt_add_one (show 0 ≤ G₀ + t * P by dsimp [G₀, residualBound]; positivity)
    have hw : 2 * G₀ + 2 * t + 4 + t * P ≤ (width : ℝ) := Nat.le_ceil _
    have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hGR : 0 ≤ G₀ := by dsimp [G₀, residualBound]; positivity
    have he : ((upper - lower : ℤ) : ℝ) ≤ width := by
      dsimp [upper, lower]
      push_cast
      linarith
    exact_mod_cast he
  let remaining := remainingInventory a c B.R k S
  let V : ℝ := ∑ z ∈ Finset.univ.erase c, p z * remaining z
  have hfaceTotal : (∑ i, (face i : ℝ)) ≤ V := by
    have hs := owner_priced_total_face_le a U.price U.awards.bundle U.awards.face U.awards.income
      remaining p U.awards.complete (fun i => (hm.trans_le (U.price_bounds i).1).le)
      (fun i => add_nonneg (U.awards.batch.income_nonneg i) (U.awards.common.income_nonneg i))
      U.awards.owner_value hamax
    have hremc : remaining c = 0 := by simp [remaining, remainingInventory]
    have he : (∑ z, (remaining z : ℝ) * p z) = V := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c)]
      simp only [hremc, Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro z _; ring
    exact hs.trans_eq he
  have hbudget := budget_finances_remaining a c B k p ha hp hzero hstock
  have hKR : (n : ℝ) * width + ((n : ℝ) - 1) * V ≤ (K : ℝ) := by
    dsimp [K, multiFreeCoins]
    push_cast
    change (n : ℝ) * width + ((n : ℝ) - 1) * V ≤
      (k c : ℝ) - n * (reserve t m : ℝ) - ∑ z ∈ S, (B.K z : ℝ)
    change (n : ℝ) * reserve t m + n * (width : ℝ) +
      (∑ z ∈ S, (B.K z : ℝ)) + ((n : ℝ) - 1) * V ≤ k c at hbudget
    linarith
  have hK : 0 ≤ K := by
    have hV : 0 ≤ V := Finset.sum_nonneg fun z _ => mul_nonneg (hp z) (Nat.cast_nonneg _)
    have hw : (0 : ℝ) ≤ width := Nat.cast_nonneg _
    have hKR0 : (0 : ℝ) ≤ K := by nlinarith
    exact_mod_cast hKR0
  have hfund : ((n : ℤ) - 1) * (∑ i, face i) + n * (upper - lower) ≤ K := by
    have hwR : (upper : ℝ) - lower ≤ width := by exact_mod_cast hwidth
    have hleface := mul_le_mul_of_nonneg_left hfaceTotal (show 0 ≤ (n : ℝ) - 1 by linarith)
    have hlewidth := mul_le_mul_of_nonneg_left hwR (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hr : (((n : ℤ) - 1) * (∑ i, face i) + n * (upper - lower) : ℤ) ≤ (K : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast hr
  have hfinancial := fund_coin_accounts face extra K lower upper hface hextra hfund
  have hhalf : 2 * (Finset.univ.filter (fun i => f i = U.protectedClass)).card ≤ n := by
    simpa only [multiClassSize, Fintype.card_subtype] using U.protected_half
  obtain ⟨accounts⟩ := exists_cash_accounts f U.protectedClass U.price (fun i => face i + extra i) K hhalf hK hfinancial
  refine ⟨⟨minAgent, hminClass, hleast, charge, (fun _ => rfl), (fun C => (hcdata C).1),
    ?_, hK, ?_, ?_⟩⟩
  · intro i
    exact (hcdata (f i)).2 ⟨i, rfl⟩
  · simpa only [face, extra, add_assoc] using hfinancial
  · simpa only [face, extra, add_assoc] using accounts

end FairInventories.FullSupport
