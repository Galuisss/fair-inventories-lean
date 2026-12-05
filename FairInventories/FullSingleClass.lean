import FairInventories.FullSingleAwards
import FairInventories.FullCoinRounding
import FairInventories.FullClassLedger
import FairInventories.FullGlobalStock

namespace FairInventories.FullSupport

open StableEF

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G]
    [DecidableEq A] [DecidableEq G]

noncomputable def extendTrade (Z : Finset G) (trade : A → Z → ℤ) (i : A) (z : G) : ℤ :=
  if hz : z ∈ Z then trade i ⟨z,hz⟩ else 0

theorem extendTrade_on (Z : Finset G) (trade : A → Z → ℤ) (i : A) (z : Z) :
    extendTrade Z trade i z = trade i z := by simp [extendTrade]

theorem extendTrade_off (Z : Finset G) (trade : A → Z → ℤ) (i : A) {z : G} (hz : z ∉ Z) :
    extendTrade Z trade i z = 0 := by simp [extendTrade,hz]

theorem extendTrade_sum (Z : Finset G) (trade : A → Z → ℤ) (i : A) :
    (∑ z,extendTrade Z trade i z) = ∑ z : Z,trade i z := by
  classical
  calc
    _ = ∑ z ∈ Z,extendTrade Z trade i z := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hz; exact extendTrade_off Z trade i hz
    _ = _ := by rw [← Finset.sum_attach]; simp only [extendTrade_on,Finset.univ_eq_attach]

theorem extendTrade_gap (Z : Finset G) (trade : A → Z → ℤ) (f : G → ℝ) (i j : A) :
    (∑ z,f z*((extendTrade Z trade j z:ℝ)-(extendTrade Z trade i z:ℝ))) =
      ∑ z : Z,f z*((trade j z:ℝ)-(trade i z:ℝ)) := by
  classical
  calc
    _ = ∑ z ∈ Z,f z*((extendTrade Z trade j z:ℝ)-(extendTrade Z trade i z:ℝ)) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hz; simp [extendTrade_off Z trade _ hz]
    _ = _ := by rw [← Finset.sum_attach]; simp only [extendTrade_on,Finset.univ_eq_attach]

/-- Settlement for one class with a common payment price.  The hypotheses are
physical reserves, a priced allocation, and the complete deferred common pool. -/
theorem single_class_settlement (a : A → G → ℝ) (c b : G) (h m : ℝ) (t : ℕ)
    (M : G → ℕ) (F poolStock : G → ℕ) (price : G → ℝ) (K : ℕ) (Z : Finset G)
    (B : ClassAwards a (fun _ => h) F)
    (ht : 1 ≤ t) (hcard : Fintype.card G ≤ t) (hm : 0 < m) (hh : m ≤ h ∧ h ≤ 1)
    (hc : ∀ i,a i c = 1) (hb : ∀ i,a i b = h) (ha : ∀ i z,0 ≤ a i z)
    (hprice : ∀ z,0 ≤ price z)
    (hcommon : ∀ i z,0 < poolStock z → a i z = price z)
    (hα : ∀ i,h*B.income i ≤ residualBound t)
    (hcZ : c ∉ Z) (hbZ : b ∉ Z)
    (hreserve : reserve t m ≤ M b)
    (htradeReserve : ∀ z ∈ Z,5 ≤ M z)
    (hbase : ∀ i z,0 < M z →
      h*(1-deviation (fun (i : A) (z : Z) => a i z/h-1) i) ≤ a i z)
    (herror : (∑ z : Z,Finset.univ.sup' Finset.univ_nonempty
      (fun i => |a i z/h-1|)) ≤ 1/64)
    (hfund : ((Fintype.card A:ℤ)-1)*(∑ i,B.face i) ≤ K) :
    FeasibleEFX a ((fun z => Fintype.card A*M z) +
      (F+deferredCommonStock price h poolStock) + Pi.single c K) := by
  classical
  have hpos : 0 < h := hm.trans_le hh.1
  have hn : (0:ℤ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  let X : ℤ := ((K:ℤ)+∑ i,B.face i)/Fintype.card A
  let r : ℤ := ((K:ℤ)+∑ i,B.face i)%Fintype.card A
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hn.ne'
  have hrlt : r < Fintype.card A := Int.emod_lt_of_pos _ hn
  obtain ⟨U,hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ:Finset A))
    (show r.toNat ≤ Finset.univ.card by simp only [Finset.card_univ]; omega)
  let upper (i : A) : Prop := i ∈ U
  let level (i : A) : ℤ := if upper i then 1 else 0
  have levelSum : ∑ i,level i = r := by
    simp only [level,upper,← Finset.sum_filter,Finset.sum_const,Finset.filter_mem_eq_inter,
      Finset.univ_inter,nsmul_eq_mul,mul_one]
    rw [hU.2,Int.toNat_of_nonneg hr0]
  have faceFund : ∀ i,B.face i ≤ X := by
    have hf := fund_coin_accounts B.face (fun _ => 0) K 0 0 B.face_nonneg
      (by simp) (by simpa using hfund)
    simpa [X] using hf
  let cash (i : A) : ℕ := (X+level i-B.face i).toNat
  have cashNonneg (i) : 0 ≤ X+level i-B.face i := by
    have : 0 ≤ level i := by dsimp [level]; split_ifs <;> norm_num
    linarith [faceFund i]
  have cashCast (i) : (cash i:ℤ)=X+level i-B.face i := Int.toNat_of_nonneg (cashNonneg i)
  have cashSum : ∑ i,cash i = K := by
    apply free_coin_nat_balance B.face level K X r
    · dsimp [X,r]; simpa [mul_comm] using (Int.ediv_mul_add_emod (K+∑ i,B.face i) (Fintype.card A)).symm
    · exact levelSum
    · exact faceFund
    · intro i; dsimp [level]; split_ifs <;> norm_num
  obtain ⟨ℓ,q,hq,hoption,hspan,hqbound,_⟩ := ordinary_coin_rounding (fun _ : A => h)
    B.income upper m (residualBound t) (reserve t m) hm (fun _ => hh)
    (fun _ _ => by linarith) (fun i => ⟨B.income_nonneg i,hα i⟩) (fun _ _ _ _ => le_rfl)
  let d (i : A) (z : Z) := a i z/h-1
  let error (z : Z) := Finset.univ.sup' Finset.univ_nonempty (fun i => |d i z|)
  let score (i : A) : ℝ := q i+B.income i+ℓ i
  obtain ⟨trade,pool,hpool,hbalance,hbound,hsettle,hdelete⟩ :=
    settle_deferred_common_pool d score error price h poolStock hpos hprice
      (fun i j => hspan j i) (fun i z => by dsimp [error]; exact Finset.le_sup' (fun i : A => |d i z|) (Finset.mem_univ i)) herror
  let T := extendTrade Z trade
  let pval (i : A) := util (fun z => price z/h) (pool i)
  let Y := settledBundle M B.bundle pool c b X 0 (reserve t m) 0 level B.face q T
  have totalTrade (z : G) : ∑ i,T i z = 0 := by
    by_cases hz : z ∈ Z
    · simpa [T,extendTrade,hz] using hbalance ⟨z,hz⟩
    · simp [T,extendTrade,hz]
  have tradeBound (i) (z : G) : |T i z| ≤ 5 := by
    by_cases hz : z ∈ Z
    · simpa [T,extendTrade,hz] using hbound i ⟨z,hz⟩
    · simp [T,extendTrade,hz]
  have tradeSum (i) : (∑ z,T i z) = ∑ z : Z,trade i z := extendTrade_sum Z trade i
  have tpay (i) : T i b = 0 := extendTrade_off Z trade i hbZ
  have tcoin (i) : T i c = 0 := extendTrade_off Z trade i hcZ
  have hqnonneg (i) : 0 ≤ q i-∑ z,T i z := by
    rw [tradeSum]
    have hZcard : Fintype.card Z ≤ t := by
      simpa only [Fintype.card_coe] using (Finset.card_le_card (Finset.subset_univ Z)).trans hcard
    have hp := reserve_payment_nonneg (t := t) (m := m) (q i) 0 (trade i) hZcard
      (by
        have hi : |(q i:ℝ)-(reserve t m:ℝ)| ≤ (residualBound t+1)/m+1 := by
          simpa only [Int.cast_natCast] using hqbound i
        linarith) (fun z => (abs_le.mp (hbound i z)).2) (by omega)
    simpa using hp
  have nonneg (i z) : 0 ≤ Y i z := by
    have B0 : (0:ℤ) ≤ B.bundle i z := by positivity
    have pool0 : (0:ℤ) ≤ pool i z := by positivity
    have cash0 := cashNonneg i
    have M0 : (0:ℤ) ≤ M z := by positivity
    have cashTerm : (0:ℤ) ≤ (Pi.single c (X+level i-B.face i):G→ℤ) z := by
      by_cases hz : z=c
      · subst z; simpa only [Pi.single_eq_same] using cash0
      · simp [Pi.single_eq_of_ne hz]
    by_cases hz : z=b
    · subst z
      have hM : (reserve t m:ℤ) ≤ M b := by exact_mod_cast hreserve
      have hval : Y i b = (M b:ℤ)+B.bundle i b+pool i b+
          (Pi.single c (X+level i-B.face i):G→ℤ) b+q i-reserve t m-∑ z,T i z := by
        simp [Y,settledBundle,tpay]; ring
      rw [hval]; linarith [hqnonneg i]
    · have hMT : (0:ℤ) ≤ (M z:ℤ)+T i z := by
        by_cases hZ : z∈Z
        · have hM : (5:ℤ) ≤ M z := by exact_mod_cast htradeReserve z hZ
          linarith [(abs_le.mp (tradeBound i z)).1]
        · rw [show T i z=0 from extendTrade_off Z trade i hZ]; exact M0
      have hval : Y i z = (M z:ℤ)+B.bundle i z+pool i z+
          (Pi.single c (X+level i-B.face i):G→ℤ) z+T i z := by
        simp [Y,settledBundle,Pi.single_eq_of_ne hz]
      rw [hval]; linarith
  have poolValue (i j) : util (a i) (pool j)=h*pval j := by
    change (∑ z,a i z*pool j z)=h*(∑ z,(price z/h)*pool j z)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : pool j z=0
    · simp [hz]
    · have hk : 0 < poolStock z := by
        have hj : pool j z ≤ deferredCommonStock price h poolStock z :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq (hpool z)
        have hd : deferredCommonStock price h poolStock z ≤ poolStock z := by
          dsimp [deferredCommonStock]; split_ifs <;> omega
        exact (Nat.pos_of_ne_zero hz).trans_le (hj.trans hd)
      rw [hcommon i z hk]; field_simp
  have pref (i j) : util (a i) (B.bundle j)-(B.face j:ℝ)-h*B.income j ≤
      util (a i) (B.bundle i)-(B.face i:ℝ)-h*B.income i := by
    linarith [B.observer_value i j,B.owner_value i]
  have options (i j) : (level j:ℝ)/h-ℓ j ≤ (level i:ℝ)/h-ℓ i := by
    by_cases hi : upper i <;> by_cases hj : upper j <;> simpa [level,hi,hj] using hoption i j
  have settle (i j) :
      ((q j:ℝ)+B.income j+ℓ j+pval j)-((q i:ℝ)+B.income i+ℓ i+pval i)+
      (∑ z,(a i z/h-1)*((T j z:ℝ)-(T i z:ℝ))) ≤ 1-deviation d i := by
    rw [show (∑ z,(a i z/h-1)*((T j z:ℝ)-(T i z:ℝ))) =
      ∑ z : Z,d i z*((trade j z:ℝ)-(trade i z:ℝ)) from extendTrade_gap Z trade _ i j]
    simpa [score,pval] using hsettle i j
  have efx : ∀ i j z,0<Y j z → intUtil (a i) (Y j)-a i z ≤ intUtil (a i) (Y i) := by
    apply settledBundle_efx a (fun _ => h) M B.bundle pool c b X 0 (reserve t m) 0
      level B.face q T B.income ℓ pval (deviation d) (fun _ => hpos) hc hb ha
      (deviation_nonneg d) poolValue pref options settle
    intro i j z hz
    by_cases hc' : z=c
    · left; rw [hc',hc]
      nlinarith [deviation_nonneg d i]
    by_cases hb' : z=b
    · left; rw [hb',hb]
      nlinarith [deviation_nonneg d i]
    by_cases hM : 0<M z
    · exact Or.inl (hbase i z hM)
    by_cases hB : 0<B.bundle j z
    · right; left
      linarith [B.deletion_value i j z hB,B.owner_value i]
    have hp : 0<pool j z := by
      have hMz : M z=0 := by omega
      have hBz : B.bundle j z=0 := by omega
      have tnonneg : T j z ≤ 0 := by
        by_cases hZ : z∈Z
        · have := htradeReserve z hZ; omega
        · rw [show T j z=0 from extendTrade_off Z trade j hZ]
      change 0<Y j z at hz
      simp [Y,settledBundle,Pi.single_eq_of_ne hc',Pi.single_eq_of_ne hb',hMz,hBz] at hz
      omega
    right; right; left
    have hzstock : 0<poolStock z := by
      have hj : pool j z ≤ deferredCommonStock price h poolStock z :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq (hpool z)
      have hd : deferredCommonStock price h poolStock z ≤ poolStock z := by
        dsimp [deferredCommonStock]; split_ifs <;> omega
      exact hp.trans_le (hj.trans hd)
    have hd := hdelete i j z hp
    have he := mul_le_mul_of_nonneg_left hd hpos.le
    rw [hcommon i z hzstock]
    have gap := extendTrade_gap Z trade (fun z => a i z/h-1) i j
    dsimp only [d] at he
    rw [← gap] at he
    simpa [score,pval,mul_div_cancel₀ _ hpos.ne'] using he
  let correction (i : A) : G → ℤ := T i+Pi.single b (q i-reserve t m-∑ z,T i z)
  have correctionTotal (z) : ∑ i,correction i z = 0 := by
    simp only [correction,Pi.add_apply,Finset.sum_add_distrib,totalTrade]
    have hS : (∑ i,(q i-(reserve t m:ℤ)-∑ z,T i z)) = 0 := by
      simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hq]
      rw [Finset.sum_comm]; simp [totalTrade]
    by_cases hz : z=b
    · simp [hz,hS]
    · simp [Pi.single_eq_of_ne hz]
  have identify (i) :
      (fun z => (M z:ℤ)+(B.bundle i z+pool i z:ℕ)+(0:ℕ)+correction i z+
        (Pi.single c (cash i:ℤ):G→ℤ) z) = Y i := by
    funext z
    simp only [Y,settledBundle,correction,Pi.add_apply,Pi.sub_apply,Nat.cast_add,
      Nat.cast_zero,add_zero,cashCast,sub_zero]
    simp only [Pi.single_apply]
    split_ifs <;> ring
  have identifyAt (i : A) (z : G) :
      (M z:ℤ) + (B.bundle i + pool i) z + (0:ℕ) + correction i z +
        (Pi.single c (cash i:ℤ):G→ℤ) z = Y i z := congrFun (identify i) z
  apply final_stock a c (fun _ => M) (fun i => B.bundle i + pool i) (fun _ _ => 0)
    correction cash (fun z => Fintype.card A*M z) (F+deferredCommonStock price h poolStock) 0 K
  · intro z; simp
  · intro z
    change (∑ i, (B.bundle i z + pool i z)) = F z + deferredCommonStock price h poolStock z
    rw [Finset.sum_add_distrib,B.complete z,hpool z]
  · intro z; simp
  · intro z; simpa using correctionTotal z
  · exact cashSum
  · intro i z
    rw [identifyAt]
    exact nonneg i z
  · intro i j z hz
    rw [identifyAt] at hz
    change intUtil (a i) (fun z => (M z:ℤ) + (B.bundle j + pool j) z + (0:ℕ) +
        correction j z + (Pi.single c (cash j:ℤ):G→ℤ) z) - a i z ≤
      intUtil (a i) (fun z => (M z:ℤ) + (B.bundle i + pool i) z + (0:ℕ) +
        correction i z + (Pi.single c (cash i:ℤ):G→ℤ) z)
    simp_rw [identifyAt]
    exact efx i j z hz

end FairInventories.FullSupport
