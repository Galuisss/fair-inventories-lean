import FairInventories.MixedClassData
import FairInventories.MixedSeed

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

noncomputable def mixedEnvelope (c : G) (J : Finset G) (bank : G → ℕ)
    (seed : A → G → ℕ) (A₀ : ℕ) (z : G) : ℕ := by
  classical
  exact if z = c then 0 else if z ∈ J then bank z + A₀ else allocated seed z

noncomputable def mixedQuotas (k : G → ℕ) (c : G) (A₀ q : ℕ) (z : G) : ℕ := by
  classical
  exact if z = c then 0 else (k z - A₀) / q

theorem sum_constant_off_coordinate [DecidableEq G] (c : G) (N : ℕ) :
    (∑ z, if z = c then 0 else N) = (Fintype.card G - 1) * N := by
  classical
  rw [← Finset.sum_erase_add _ (fun z => if z = c then 0 else N) (Finset.mem_univ c)]
  simp only [ite_true, add_zero]
  calc
    _ = ∑ _z ∈ Finset.univ.erase c, N := by
      apply Finset.sum_congr rfl
      intro z hz
      exact ite_eq_right (Finset.ne_of_mem_erase hz)
    _ = _ := by simp

structure MixedInitialData (v : A → G → ℝ) (c : G) (k : G → ℕ) (A₀ L : ℕ) (η : ℝ) where
  J : Finset G
  coin_mem : c ∈ J
  seed : A → G → ℕ
  F : G → ℕ
  bank : G → ℕ
  large : ∀ z ∈ J, z ≠ c → A₀ ≤ k z
  reserve : ∀ z ∈ J, z ≠ c → bank z + A₀ ≤ k z
  bank_zero : bank c = 0
  bank_out : ∀ z ∉ J, bank z = 0
  bank_count : (∑ z, bank z) ≤ Fintype.card A * L
  seed_stock : ∀ z ∈ J, allocated seed z ≤ bank z + Fintype.card A * mixedB η
  seed_coin : ∀ a, seed a c = 0
  F_out : ∀ z ∈ J, F z = 0
  conservation : ∀ z ∉ J, allocated seed z + F z = k z
  seed_fair : MixedSeed (normalizedProjectionRows v J) (fun a => projectedUnit (v a) J) seed (mixedB η)
  pool : ∀ a, util (normalizedProjectionRows v J a) F ≤ util (normalizedProjectionRows v J a) (seed a)
  envelope_count : (∑ z, mixedEnvelope c J bank seed A₀ z) ≤
    (Fintype.card G - 1) * (A₀ + Fintype.card A - 1) + Fintype.card A * L + mixedB η
  F_count : (∑ z, F z) ≤
    (Fintype.card G - 1) * (A₀ + Fintype.card A - 1) + Fintype.card A * L + mixedB η
  branch :
    ((∀ a, projectedUnit (v a) J ≠ 0) ∧
      EF (normalizedProjectionRows v J) seed ∧
      (∀ a i, projectedUnit (v a) J = projectedUnit (v i) J → seed a = seed i) ∧
      ∀ a z, 0 < seed a z → z ∈ J ∧ 0 < projectedUnit (v a) J z) ∨
    ∃ a, projectedUnit (v a) J = 0

theorem exchange_positive_on_retained {v : A → G → ℝ} {J : Finset G} {k : G → ℕ}
    {x : A → G → ℕ} {η : ℝ}
    (hx : MixedExchange.Admissible (normalizedProjectionRows v J) (fun a => projectedUnit (v a) J)
      (fun a => cheapestPositive (projectedUnit (v a) J)) J k (mixedB η) x)
    (a : A) (z : G) (hz : z ∈ J) (hxp : 0 < x a z) : 0 < projectedUnit (v a) J z := by
  have hs := hx.2.1 a
  change MixedExchange.PaymentShape J (cheapestPositive (projectedUnit (v a) J)) (mixedB η) (x a) at hs
  cases hc : cheapestPositive (projectedUnit (v a) J) with
  | none =>
    simp only [hc, MixedExchange.PaymentShape] at hs
    rw [hs z hz] at hxp
    omega
  | some d =>
    simp only [hc, MixedExchange.PaymentShape] at hs
    have hzd : z = d := by by_contra hn; rw [hs.2.2 z hz hn] at hxp; omega
    rw [hzd]
    exact (cheapestPositive_spec hc).1

set_option maxHeartbeats 1600000 in
theorem exists_mixed_initial [Nonempty A] (v : A → G → ℝ) (c : G) (k : G → ℕ)
    (A₀ L : ℕ) (η : ℝ) (hA : 1 ≤ A₀) (hL : 1 ≤ L)
    (hη : 0 < η) (hη1 : η ≤ 1) (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (hvη : ∀ a z, 0 < v a z → η ≤ v a z) (hcoin : ∀ a, v a c = 0)
    (hUL : ((Fintype.card G - 1) * (A₀ - 1) : ℕ) ≤ η * (L : ℝ)) :
    Nonempty (MixedInitialData v c k A₀ L η) := by
  classical
  let q := Fintype.card A
  have hq : 0 < q := Fintype.card_pos
  have hq1 : 1 ≤ q := hq
  let J₀ := Finset.univ.filter fun z => z = c ∨ A₀ ≤ k z
  let l := mixedQuotas k c A₀ q
  have hcJ₀ : c ∈ J₀ := by simp [J₀]
  have hlc : l c = 0 := by simp [l, mixedQuotas]
  have hlarge₀ (z : G) (hz : z ∈ J₀) (hzc : z ≠ c) : A₀ ≤ k z :=
    ((Finset.mem_filter.mp hz).2).resolve_left hzc
  have hlout (z : G) (hz : z ∉ J₀) : l z = 0 := by
    have hzc : z ≠ c := by intro he; subst z; exact hz hcJ₀
    have hsmall : k z < A₀ := by
      by_contra! hn
      exact hz (by simp [J₀, hn])
    simp [l, mixedQuotas, hzc, Nat.sub_eq_zero_of_le hsmall.le]
  let D := (Fintype.card G - 1) * (A₀ + q - 1) + q * L + mixedB η
  by_cases rich : ∀ a, L ≤ ∑ z, if 0 < v a z then l z else 0
  · let u : A → G → ℝ := fun a => projectedUnit (v a) J₀
    have hn (a : A) : u a ≠ 0 := by
      intro hzero
      have hsum : (∑ z, if 0 < v a z then l z else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro z _
        by_cases hz : z ∈ J₀
        · have huv : projectedUnit (v a) J₀ z = 0 := congrFun hzero z
          rw [projectedUnit_agree hz] at huv
          have hvz : v a z = 0 := (mul_eq_zero.mp huv).resolve_left (projectionScale_pos _ _).ne'
          simp [hvz]
        · simp [hlout z hz]
      have hquota := rich a
      rw [hsum] at hquota
      omega
    let I := Set.range u
    letI : Fintype I := Fintype.ofFinite I
    let f (a : A) : I := ⟨u a, ⟨a, rfl⟩⟩
    let rep (i : I) : A := Classical.choose i.property
    let r (i : I) := v (rep i)
    have hrep (i : I) : projectedUnit (r i) J₀ = i.val := Classical.choose_spec i.property
    let s (a : A) := projectionScale (r (f a)) J₀
    have hs (a : A) : 0 < s a := projectionScale_pos _ _
    have hagree (a : A) (z : G) (hz : z ∈ (J₀ : Set G)) : u a z = s a * r (f a) z := by
      have he : projectedUnit (r (f a)) J₀ = u a := hrep (f a)
      rw [← he, projectedUnit_agree hz]
    obtain ⟨bank, hbankEF, hbankShare, hbankL, hbankPos, hbankStock⟩ :=
      exists_class_bank r u f s J₀ l L (fun i => hv (rep i)) hs hagree hlout (fun i => rich (rep i))
    have hbankOut (a : A) (z : G) (hz : z ∉ J₀) : bank a z = 0 := by
      by_contra hn
      exact hz (hbankPos a z (Nat.pos_of_ne_zero hn)).1
    have hbankCoin (a : A) : bank a c = 0 := by
      by_contra he
      have hp := (hbankPos a c (Nat.pos_of_ne_zero he)).2
      have hu0 : u a c = 0 := projectedUnit_eq_zero_of_price_zero _ _ (hcoin a)
      rw [hu0] at hp
      linarith
    let F : G → ℕ := fun z => if z ∈ J₀ then 0 else k z
    have hFJ (z : G) (hz : z ∈ J₀) : F z = 0 := by simp [F, hz]
    have hFcount : (∑ z, F z) ≤ (Fintype.card G - 1) * (A₀ - 1) := by
      apply (Finset.sum_le_sum (g := fun z => if z = c then 0 else A₀ - 1) ?_).trans_eq
        (sum_constant_off_coordinate c (A₀ - 1))
      intro z _
      by_cases hzc : z = c
      · subst z; simp [F, hcJ₀]
      · by_cases hz : z ∈ J₀
        · simp [F, hz, hzc]
        · have hs : k z < A₀ := by by_contra! hn; exact hz (by simp [J₀, hn])
          simp only [F, ite_eq_right hz, ite_eq_right hzc]
          omega
    have hwBank (a i : A) : util (normalizedProjectionRows v J₀ a) (bank i) = util (u a) (bank i) :=
      util_eq_on_positive_support _ _ _ (fun z hz => (projectedUnit_agree (hbankPos i z hz).1).symm)
    have hbankEFw : EF (normalizedProjectionRows v J₀) bank := by
      intro a i
      rw [hwBank, hwBank]
      exact hbankEF a i
    have hpool (a : A) : util (normalizedProjectionRows v J₀ a) F ≤ util (normalizedProjectionRows v J₀ a) (bank a) := by
      have hp : ∀ z, 0 < bank a z → η ≤ v a z := by
        intro z hz
        have huPos := (hbankPos a z hz).2
        change 0 < projectedUnit (v a) J₀ z at huPos
        rw [projectedUnit_agree (hbankPos a z hz).1] at huPos
        have hvPos : 0 < v a z := by nlinarith [projectionScale_pos (v a) J₀]
        exact hvη a z hvPos
      have hval := positive_bank_value_lower (v a) (bank a) L η (hbankL a) hp
      have hFval : util (v a) F ≤ (∑ z, F z : ℕ) := by
        calc
          _ ≤ ∑ z, (F z : ℝ) := by
            apply Finset.sum_le_sum
            intro z _
            simpa using mul_le_mul_of_nonneg_right (hv1 a z) (Nat.cast_nonneg (F z) : (0 : ℝ) ≤ F z)
          _ = _ := by push_cast; rfl
      have hc : ((∑ z, F z : ℕ) : ℝ) ≤ ((Fintype.card G - 1) * (A₀ - 1) : ℕ) := by exact_mod_cast hFcount
      have hvpref : util (v a) F ≤ util (v a) (bank a) := by linarith
      change util (fun z => projectionScale (v a) J₀ * v a z) F ≤
        util (fun z => projectionScale (v a) J₀ * v a z) (bank a)
      rw [util_row_scale, util_row_scale]
      exact mul_le_mul_of_nonneg_left hvpref (projectionScale_pos _ _).le
    have hbankCount : (∑ z, allocated bank z) = q * L := by
      simp only [allocated]
      rw [Finset.sum_comm]
      simp [hbankL, q]
    have hEnv : (∑ z, mixedEnvelope c J₀ (allocated bank) bank A₀ z) ≤ D := by
      have hle : (∑ z, mixedEnvelope c J₀ (allocated bank) bank A₀ z) ≤
          (∑ z, allocated bank z) + (Fintype.card G - 1) * A₀ := by
        rw [← sum_constant_off_coordinate c A₀, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro z _
        by_cases hzc : z = c
        · simp [mixedEnvelope, hzc]
        · by_cases hz : z ∈ J₀
          · simp [mixedEnvelope, hzc, hz]
          · simp [mixedEnvelope, hzc, hz, allocated, hbankOut _ z hz]
      rw [hbankCount] at hle
      have hbase : A₀ ≤ A₀ + q - 1 := by omega
      have hm := Nat.mul_le_mul_left (Fintype.card G - 1) hbase
      dsimp [D]
      omega
    have hFD : (∑ z, F z) ≤ D := by
      have hbase : A₀ - 1 ≤ A₀ + q - 1 := by omega
      have hm := Nat.mul_le_mul_left (Fintype.card G - 1) hbase
      dsimp [D]
      omega
    refine ⟨⟨J₀, hcJ₀, bank, F, allocated bank, hlarge₀, ?_, ?_, ?_, hbankCount.le,
      ?_, hbankCoin, hFJ, ?_, mixedSeed_of_ef (mixedB η) (fun a z =>
        mul_nonneg (projectionScale_pos _ _).le (hv a z)) hbankEFw, hpool, hEnv, hFD, ?_⟩⟩
    · intro z hz hzc
      have hr := quota_reserve (k z) A₀ q (hlarge₀ z hz hzc)
      have hs := hbankStock z
      change allocated bank z ≤ q * l z at hs
      have hlz : l z = (k z - A₀) / q := by simp [l, mixedQuotas, hzc]
      rw [hlz] at hs
      omega
    · simp [allocated, hbankCoin]
    · intro z hz; simp [allocated, hbankOut _ z hz]
    · intro z _; omega
    · intro z hz; simp [allocated, hbankOut _ z hz, F, hz]
    · refine Or.inl ⟨hn, hbankEFw, ?_, hbankPos⟩
      intro a i hai
      exact hbankShare a i (Subtype.ext hai)
  · push Not at rich
    obtain ⟨i₀, hlow⟩ := rich
    let J := J₀.filter fun z => v i₀ z = 0
    have hcJ : c ∈ J := by simp [J, hcJ₀, hcoin]
    have hlarge (z : G) (hz : z ∈ J) (hzc : z ≠ c) : A₀ ≤ k z :=
      hlarge₀ z (Finset.mem_filter.mp hz).1 hzc
    obtain ⟨seed, hseed, hpool⟩ := exists_normalized_pool_closed v J k η hη hη1 hv hv1 hvη
    let F := MixedExchange.outsidePool J k seed
    have hFJ (z : G) (hz : z ∈ J) : F z = 0 := by simp [F, MixedExchange.outsidePool, hz]
    have hconserve (z : G) (hz : z ∉ J) : allocated seed z + F z = k z :=
      MixedExchange.outside_conservation hseed z hz
    have hseedCoin (a : A) : seed a c = 0 := by
      by_contra hn
      have hp := exchange_positive_on_retained hseed a c hcJ (Nat.pos_of_ne_zero hn)
      rw [projectedUnit_eq_zero_of_price_zero _ _ (hcoin a)] at hp
      linarith
    let weight (z : G) : ℕ := if 0 < v i₀ z then l z else 0
    have hwc : weight c = 0 := by simp [weight, hlc]
    have hlow' : (∑ z, weight z) ≤ L - 1 := by dsimp [weight]; omega
    have hpoint (z : G) (hzc : z ≠ c) (hz : z ∉ J) : k z ≤ A₀ + q - 1 + q * weight z := by
      by_cases hz₀ : z ∈ J₀
      · have hnonzero : v i₀ z ≠ 0 := by
          intro he
          exact hz (Finset.mem_filter.mpr ⟨hz₀, he⟩)
        have hp : 0 < v i₀ z := lt_of_le_of_ne (hv i₀ z) (Ne.symm hnonzero)
        have hk := stock_le_quota (k z) A₀ q (hlarge₀ z hz₀ hzc) hq
        simpa [weight, hp, l, mixedQuotas, hzc] using hk
      · have hsmall : k z < A₀ := by by_contra! hn; exact hz₀ (by simp [J₀, hn])
        omega
    have hboth : (∑ z, (mixedEnvelope c J 0 seed A₀ z + F z)) ≤ D := by
      have hle : (∑ z, (mixedEnvelope c J 0 seed A₀ z + F z)) ≤
          (∑ z, if z = c then 0 else A₀ + q - 1) + q * ∑ z, weight z := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro z _
        by_cases hzc : z = c
        · subst z; simp [mixedEnvelope, hFJ c hcJ, hwc]
        · by_cases hz : z ∈ J
          · simp only [mixedEnvelope, ite_eq_right hzc, ite_eq_left hz, Pi.zero_apply, zero_add, hFJ z hz, add_zero]
            have hb : A₀ ≤ A₀ + q - 1 := by omega
            omega
          · have hc := hconserve z hz
            have hp := hpoint z hzc hz
            simpa [mixedEnvelope, hzc, hz] using (show allocated seed z + F z ≤ A₀ + q - 1 + q * weight z by omega)
      rw [sum_constant_off_coordinate c (A₀ + q - 1)] at hle
      have hm := Nat.mul_le_mul_left q hlow'
      have hsub : L - 1 ≤ L := Nat.sub_le _ _
      dsimp [D]
      nlinarith
    have hEnv : (∑ z, mixedEnvelope c J 0 seed A₀ z) ≤ D := by
      apply le_trans _ hboth
      exact Finset.sum_le_sum fun z _ => Nat.le_add_right _ _
    have hFD : (∑ z, F z) ≤ D := by
      apply le_trans _ hboth
      exact Finset.sum_le_sum fun z _ => Nat.le_add_left _ _
    have hu₀ : projectedUnit (v i₀) J = 0 := by
      ext z
      by_cases hz : z ∈ J
      · have he := (Finset.mem_filter.mp hz).2
        simp [projectedUnit, hz, he]
      · simp [projectedUnit, hz]
    refine ⟨⟨J, hcJ, seed, F, 0, hlarge, ?_, rfl, ?_, ?_, ?_, hseedCoin, hFJ,
      hconserve, ?_, hpool, hEnv, hFD, Or.inr ⟨i₀, hu₀⟩⟩⟩
    · intro z hz hzc; simpa using hlarge z hz hzc
    · intro z _; rfl
    · simp
    · intro z hz
      simpa using MixedExchange.payment_stock_le hseed z hz
    · apply mixedSeed_of_exchange (normalizedProjectionRows v J) (fun a => projectedUnit (v a) J) J k seed (mixedB η)
      · exact fun a => projectedUnit_nonneg (hv a) J
      · intro a z hz
        have hz' : z ∉ J := hz
        simp [projectedUnit, hz']
      · intro a z hz; exact (projectedUnit_agree hz).symm
      · exact hseed

end FairInventories
