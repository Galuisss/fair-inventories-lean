import FairInventories.FullClassPayments
import FairInventories.FullBase
import FairInventories.FullMultiAwards

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq A] [DecidableEq G]

noncomputable abbrev MultiClass (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) :=
  ProfileClass a (activeSet a c B.R k) (delta t m) B.θ

noncomputable abbrev multiClassOf (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) :=
  classOf a (activeSet a c B.R k) (delta t m) B.θ

noncomputable abbrev multiClassSize (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (C : MultiClass a c B k) :=
  Fintype.card {i : A // multiClassOf a c B k i = C}

structure MultiSetup (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (p : G → ℝ) where
  pay : MultiClass a c B k → G
  pay_mem : ∀ C, pay C ∈ insert c (activeSet a c B.R k)
  price : A → ℝ
  price_eq : ∀ i, price i = a i (pay (multiClassOf a c B k i))
  price_bounds : ∀ i, m ≤ price i ∧ price i ≤ 1
  price_span : ∀ i j, multiClassOf a c B k i = multiClassOf a c B k j → |price i - price j| ≤ delta t m
  cheap : ∀ i z, z ∈ insert c (activeSet a c B.R k) → 0 < a i z → price i - 2 * delta t m ≤ a i z
  protectedClass : MultiClass a c B k
  receiver : MultiClass a c B k
  class_ne : protectedClass ≠ receiver
  smallest : ∀ C, multiClassSize a c B k protectedClass ≤ multiClassSize a c B k C
  protected_half : 2 * multiClassSize a c B k protectedClass ≤ Fintype.card A
  receiver_size : multiClassSize a c B k protectedClass ≤ multiClassSize a c B k receiver
  winner : A
  winner_class : multiClassOf a c B k winner = protectedClass
  winner_min : ∀ i, multiClassOf a c B k i = protectedClass → price winner ≤ price i
  awards : MultiAwards a price (remainingInventory a c B.R k (activeSet a c B.R k)) p winner
  income_bound : ∀ i, price i * awards.income i ≤ residualBound t
  batch_income_bound : ∀ i, price i * awards.batch.income i ≤ 2 * ((t - 1 : ℕ) : ℝ)

set_option maxHeartbeats 800000 in
theorem exists_multi_setup (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (p : G → ℝ)
    (ht : 1 ≤ t) (hcard : Fintype.card G ≤ t) (hm : 0 < m)
    (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    (hmin : ∀ i z, 0 < a i z → m ≤ a i z)
    (hp : ∀ z, 0 ≤ p z) (hamax : ∀ i z, a i z ≤ p z) (hmax : ∀ z, ∃ i, a i z = p z)
    (hqualify : ∀ z, (¬∀ i j, a i z = a j z) → ∃ i, 1 ≤ a i z)
    (hmany : ∃ i j, multiClassOf a c B k i ≠ multiClassOf a c B k j) :
    Nonempty (MultiSetup a c B k p) := by
  classical
  let S := activeSet a c B.R k
  let C := MultiClass a c B k
  let f : A → C := multiClassOf a c B k
  let size : C → ℕ := multiClassSize a c B k
  obtain ⟨pay, hmem, hprice, hspan, hcheap⟩ := exists_class_payments a c S B.θ ht hm hc ha hmin
  let price (i : A) := a i (pay (f i))
  have hprice' (i : A) : m ≤ price i ∧ price i ≤ 1 := hprice i
  obtain ⟨i, j, hij⟩ := hmany
  letI : Nontrivial C := ⟨⟨f i, f j, hij⟩⟩
  obtain ⟨C₀, receiver, hne, hsmall, hhalf⟩ := smallest_class_bound size (sum_class_sizes a S (delta t m) B.θ)
  obtain ⟨w, hw⟩ := Finite.exists_min (fun i : {i : A // f i = C₀} => price i)
  let winner : A := w.val
  have hwclass : f winner = C₀ := w.property
  have hwmin (i : A) (hi : f i = C₀) : price winner ≤ price i := hw ⟨i, hi⟩
  let remaining := remainingInventory a c B.R k S
  obtain ⟨awards⟩ := exists_multi_awards a price remaining p winner
    (fun i => ⟨hm.trans_le (hprice' i).1, (hprice' i).2⟩) hp hamax hmax hqualify
  have hremainingCoin : remaining c = 0 := by simp [remaining, remainingInventory]
  let T := Finset.univ.filter fun z => 0 < highAwardStock p remaining z
  have hT : T ⊆ Finset.univ.erase c := by
    intro z hz
    have hpz := (Finset.mem_filter.mp hz).2
    have hzc : z ≠ c := by
      intro he
      subst z
      simp [highAwardStock, hremainingCoin] at hpz
    exact Finset.mem_erase.mpr ⟨hzc, Finset.mem_univ z⟩
  have hTcard : T.card ≤ t - 1 := by
    have hle := Finset.card_le_card hT
    have hcG : c ∈ (Finset.univ : Finset G) := Finset.mem_univ c
    rw [Finset.card_erase_of_mem hcG, Finset.card_univ] at hle
    omega
  have hbatch (i : A) : price i * awards.batch.income i ≤ 2 * ((t - 1 : ℕ) : ℝ) := by
    have hb := awards.batch_income i
    have ht' : (T.card : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hTcard
    change price i * awards.batch.income i ≤ 2 * (T.card : ℝ) at hb
    linarith
  have hincome (i : A) : price i * awards.income i ≤ residualBound t := by
    have hb := hbatch i
    have hcom := awards.common.income_lt_one i
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht]; norm_num
    rw [hsub] at hb
    simp only [MultiAwards.income, Pi.add_apply, mul_add, residualBound]
    linarith
  refine ⟨⟨pay, hmem, price, (fun _ => rfl), hprice', hspan, hcheap,
    C₀, receiver, hne, hsmall, hhalf, hsmall receiver, winner, hwclass, hwmin, awards, hincome, hbatch⟩⟩

end FairInventories.FullSupport
