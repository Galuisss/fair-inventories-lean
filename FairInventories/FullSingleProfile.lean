import FairInventories.FullSingleClass
import FairInventories.FullBase
import FairInventories.FullClassPayments
import FairInventories.FullCorrections
import FairInventories.FullRemainingBudget
import FairInventories.FullFaceBudget

namespace FairInventories.FullSupport

variable {A G : Type* } [Fintype A] [Nonempty A] [Fintype G]
    [DecidableEq A] [DecidableEq G]

/-- The one-profile-class branch of the full-support inventory theorem. -/
theorem feasibleEFX_single_profile (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (p : G → ℝ)
    (ht : 1 ≤ t) (hcard : Fintype.card G ≤ t) (hm : 0 < m)
    (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    (hmin : ∀ i z, 0 < a i z → m ≤ a i z)
    (hp : ∀ z, 0 ≤ p z) (hamax : ∀ i z, a i z ≤ p z) (hmax : ∀ z, ∃ i, a i z = p z)
    (hqualify : ∀ z, (¬∀ i j, a i z = a j z) → ∃ i, 1 ≤ a i z)
    (hone : ∀ i j, classOf a (activeSet a c B.R k) (delta t m) B.θ i =
      classOf a (activeSet a c B.R k) (delta t m) B.θ j)
    (hstock : budget (Fintype.card A) t m P c B.R B.K p ≤ k c) : FeasibleEFX a k := by
  classical
  letI : Nonempty G := ⟨c⟩
  let S := activeSet a c B.R k
  let rep : A := Classical.arbitrary A
  let base := inventoryBase a c B.R k S t m B.θ B.u
  let M := base rep
  let remaining := remainingInventory a c B.R k S
  have hcS : c ∉ S := by intro hz; exact ((activeSet_spec a c B.R k c).mp hz).1 rfl
  have same (i : A) : base i = M :=
    inventoryBase_same_class a c B.R k S B.θ B.u ht hm hc ha (hone i rep)
  have baseTotal (z : G) : (∑ i, base i z) = Fintype.card A * M z := by simp_rw [same]; simp
  have activePositive (i : A) {z : G} (hz : z ∈ S) : 0 < a i z := by
    obtain ⟨_, ⟨j, hj⟩, _, _⟩ := (activeSet_spec a c B.R k z).mp hz
    exact (same_class_support (hone i j) hz (ha i z) (ha j z)).mpr hj
  obtain ⟨b, hbmem, hbconstant, hbprice, hcheap⟩ :=
    exists_single_class_payment a c S B.θ ht hm hc ha hmin hone hqualify
  let h := a rep b
  have hbh (i : A) : a i b = h := hbconstant i rep
  have hh : m ≤ h ∧ h ≤ 1 := hbprice rep
  have hpos : 0 < h := hm.trans_le hh.1
  obtain ⟨F, poolStock, awards, hsplit, hpoolStock, hpoolCommon, hincome⟩ :=
    exists_single_class_awards a p remaining h ⟨hpos, hh.2⟩ hp hamax hmax hqualify
  let Z := correctionTypes a (fun _ : A => h) S
  have hcZ : c ∉ Z := coin_not_correction a (fun _ : A => h) S c hc (fun _ => hh.2)
  have hbZ : b ∉ Z := by
    have heq : (fun _ : A => h) = (fun i => a i b) := funext fun i => (hbh i).symm
    change b ∉ correctionTypes a (fun _ : A => h) S
    rw [heq]; exact payment_not_correction a b S
  have support (i j : A) (z : G) (hz : z ∈ S) : (0 < a i z ↔ 0 < a j z) :=
    same_class_support (hone i j) hz (ha i z) (ha j z)
  have errorBound : (∑ z : Z, Finset.univ.sup' Finset.univ_nonempty
      (fun i => |a i z/h-1|)) ≤ 1/64 := by
    apply correction_error_sum a (fun _ : A => h) S ht hm hcard (fun _ => hh.1)
    · intro i j z hz; exact same_class_bid_span (delta_pos ht hm) ha (hone i j) hz
    · intro i j; simp [(delta_pos ht hm).le]
    · intro i z hz hpoz
      have he := hcheap i z (Finset.mem_insert_of_mem hz) hpoz
      rw [hbh] at he
      linarith [(delta_pos ht hm)]
    · exact support
  have payReserve : reserve t m ≤ M b := by
    rcases Finset.mem_insert.mp hbmem with hbc | hbS
    · rw [hbc]
      change reserve t m ≤ base rep c
      simp only [base, inventoryBase, Pi.add_apply, positiveRounds, hc, zero_lt_one, ite_true]
      simp only [inventoryQuota, ite_true]
      omega
    · have hbne : b≠c := ((activeSet_spec a c B.R k b).mp hbS).1
      exact (Nat.le_add_right (reserve t m) 10).trans
        (inventoryBase_reserve a c B.R k S t m B.θ B.u rep hbS hbne (activePositive rep hbS))
  have tradeReserve (z : G) (hz : z ∈ Z) : 5 ≤ M z := by
    have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
    have hzne := ((activeSet_spec a c B.R k z).mp hzS).1
    have hr := inventoryBase_reserve a c B.R k S t m B.θ B.u rep hzS hzne (activePositive rep hzS)
    change reserve t m + 10 ≤ M z at hr
    omega
  have basePrice (i : A) (z : G) (hz : 0 < M z) :
      h * (1-deviation (fun (i : A) (z : Z) => a i z/h-1) i) ≤ a i z := by
    by_cases hzc : z = c
    · rw [hzc, hc]
      nlinarith [deviation_nonneg (fun (i : A) (z : Z) => a i z/h-1) i]
    by_cases hzS : z ∈ S
    · exact correction_minimum_price a (fun _ : A => h) S (fun _ => hpos) i hzS (activePositive i hzS)
    have hhigh : ∀j, 1 ≤ a j z := by
      by_contra hn
      have bank0 := bankAllocation_outside a c S t m B.θ B.u hzc hzS rep
      have hm0 : M z = 0 := by simp [M, base, inventoryBase, bank0, positiveRounds, inventoryQuota, hzc, hzS, hn]
      omega
    nlinarith [hhigh i, deviation_nonneg (fun (i : A) (z : Z) => a i z/h-1) i]
  have hzero (z : G) (hz : ∀ i, a i z = 0) : p z = 0 := by
    obtain ⟨i, hi⟩ := hmax z
    exact hi.symm.trans (hz i)
  have financed := budget_finances_remaining a c B k p ha hp hzero hstock
  have baseCoin : Fintype.card A * M c = (∑ z ∈ S, B.K z) + Fintype.card A * reserve t m := by
    rw [←baseTotal]
    have he := inventoryBase_coin a c B.R k S t m B.θ B.u hcS hc ha
    change (∑ i, base i c) = (∑ z ∈ S, columnCoins (fun i => a i z) t m (B.θ z)) + _ at he
    rw [he]
    congr 1
    apply Finset.sum_congr rfl; intro z hz
    obtain ⟨_, hpoz, hbelow, _⟩ := (activeSet_spec a c B.R k z).mp hz
    exact (B.candidate z hpoz hbelow).2.symm
  have baseCoinR : (Fintype.card A: ℝ) * M c = (∑ z ∈ S, (B.K z: ℝ)) +
      Fintype.card A * reserve t m := by exact_mod_cast baseCoin
  have nonnegTail : 0 ≤ (Fintype.card A: ℝ)-1 := by
    exact_mod_cast (show (0: ℤ) ≤ Fintype.card A-1 by have := Fintype.card_pos (α:= A); omega)
  have valuedRemaining : 0 ≤ ∑ z ∈ Finset.univ.erase c, p z * remaining z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hp z) (Nat.cast_nonneg _)
  have baseCoinLe : Fintype.card A * M c ≤ k c := by
    have hceil : (0: ℝ) ≤ Fintype.card A * ⌈2 * residualBound t + 2 * t + 4 + t * P⌉₊ := by positivity
    have htail := mul_nonneg nonnegTail valuedRemaining
    have hf : (Fintype.card A: ℝ) * M c ≤ k c := by linarith [financed, baseCoinR]
    exact_mod_cast hf
  let K := k c-Fintype.card A * M c
  have kReal : (K: ℝ) = (k c: ℝ)-Fintype.card A * M c := by
    dsimp [K]; rw [Nat.cast_sub baseCoinLe, Nat.cast_mul]
  have faceBound : (∑ i, (awards.face i: ℝ)) ≤ ∑ z ∈ Finset.univ.erase c, p z * remaining z := by
    have hf := owner_priced_total_face_le a (fun _ : A => h) awards.bundle awards.face awards.income F p
      awards.complete (fun _ => hpos.le) awards.income_nonneg awards.owner_value hamax
    have hF (z : G) : F z ≤ remaining z := by have he:= congrFun hsplit z; change F z + _ = _ at he; omega
    have remCoin : remaining c = 0 := by simp [remaining, remainingInventory]
    calc
      _ ≤ ∑ z, (F z: ℝ) * p z := hf
      _ ≤ ∑ z, p z * remaining z := Finset.sum_le_sum fun z _ => by
        have hfz : (F z: ℝ) ≤ remaining z := by exact_mod_cast hF z
        nlinarith [mul_le_mul_of_nonneg_left hfz (hp z)]
      _ = _ := by rw [←Finset.sum_erase_add _ _ (Finset.mem_univ c)]; simp [remCoin]
  have funded : ((Fintype.card A: ℤ)-1) * (∑ i, awards.face i) ≤ K := by
    have hceil : (0: ℝ) ≤ Fintype.card A * ⌈2 * residualBound t + 2 * t + 4 + t * P⌉₊ := by positivity
    have hf := mul_le_mul_of_nonneg_left faceBound nonnegTail
    have hh : ((Fintype.card A: ℝ)-1) * (∑ i, (awards.face i: ℝ)) ≤ K := by linarith [financed, baseCoinR, kReal]
    exact_mod_cast hh
  have result := single_class_settlement a c b h m t M F poolStock p K Z awards
    ht hcard hm hh hc hbh ha hp hpoolCommon
    (fun i => by
      dsimp [residualBound]
      have hcR : (Fintype.card G: ℝ) ≤ t := by exact_mod_cast hcard
      linarith [hincome i])
    hcZ hbZ payReserve tradeReserve basePrice errorBound funded
  have stock : ((fun z => Fintype.card A * M z) + (F + deferredCommonStock p h poolStock) + Pi.single c K) = k := by
    rw [hsplit]
    funext z
    by_cases hzc : z = c
    · subst z
      simp only [Pi.add_apply, Pi.single_eq_same]
      have remCoin : remaining c = 0 := by simp [remaining, remainingInventory]
      rw [remCoin]; dsimp [K]; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hzc, add_zero]
      rw [←baseTotal]
      exact inventoryBase_complete_noncoin a c B k ha hzc
  rw [stock] at result
  exact result

end FairInventories.FullSupport
