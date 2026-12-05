import FairInventories.MixedPreparation
import FairInventories.MixedRounds
import FairInventories.MixedAsymptotics
import FairInventories.MixedRationalBudget

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

def MixedSeparated (v : A → G → ℝ) (c : G) (σ : ℝ) : Prop :=
  ∀ J : Finset G, c ∈ J → ∀ a i,
    projectedUnit (v a) J ≠ 0 → projectedUnit (v i) J ≠ 0 →
    projectedUnit (v a) J ≠ projectedUnit (v i) J →
    σ ^ 2 ≤ 1 - projectedUnit (v a) J ⬝ᵥ projectedUnit (v i) J

set_option maxHeartbeats 1200000 in
theorem feasibleEFX_single_positive_coin (v : A → G → ℝ) (c : G) (p : A) (η σ : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (hvη : ∀ a z, 0 < v a z → η ≤ v a z)
    (hpc : 0 < v p c) (hzc : ∀ a, a ≠ p → v a c = 0)
    (hsep : MixedSeparated v c σ) (k : G → ℕ)
    (hk : mixedSingleM (Fintype.card A) (Fintype.card G) η σ ≤ k c) :
    FeasibleEFX v k := by
  classical
  let Z := {a : A // a ≠ p}
  let vZ : Z → G → ℝ := fun a => v a.val
  let n := Fintype.card A
  let q := Fintype.card Z
  let t := Fintype.card G
  let A₁ := mixedSingleA n η σ
  let b := mixedB η
  let H := mixedH b σ
  let J := Finset.univ.filter fun z => z = c ∨ A₁ ≤ k z
  let u : Z → G → ℝ := fun a => projectedUnit (vZ a) J
  let w := normalizedProjectionRows vZ J
  let cheap : Z → Option G := fun a => cheapestPositive (u a)
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨p⟩
  have hq : q < n := Fintype.card_subtype_lt (x := p) (by simp)
  have hcJ : c ∈ J := by simp [J]
  have hbudget : q * b + 2 * q ^ 2 * H + q * (n + b) ≤ A₁ - 1 := by
    simpa [n, q, b, H, A₁, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      mixedSingle_cost_le hn hq hη hη1 hσ hσ1
  have hs (a : Z) : 0 < projectionScale (vZ a) J := projectionScale_pos _ _
  have hunit (a : Z) (ha : u a ≠ 0) : u a ⬝ᵥ u a = 1 :=
    projectedUnit_self (projectedSize_pos_of_unit_ne_zero ha)
  have hup (a : Z) (z : G) : 0 ≤ u a z := projectedUnit_nonneg (hv a.val) J z
  have huout (a : Z) (z : G) (hz : z ∉ (J : Set G)) : u a z = 0 := by
    change z ∉ J at hz
    simp [u, projectedUnit, hz]
  have hagree (a : Z) (z : G) (hz : z ∈ (J : Set G)) : w a z = u a z :=
    (projectedUnit_agree hz).symm
  have husep (a i : Z) (ha : u a ≠ 0) (hi : u i ≠ 0) (hai : u a ≠ u i) :
      σ ^ 2 ≤ 1 - u a ⬝ᵥ u i := hsep J hcJ a.val i.val ha hi hai
  obtain ⟨x₀, hx₀, hpool₀⟩ := exists_normalized_pool_closed vZ J k η hη hη1
    (fun a => hv a.val) (fun a => hv1 a.val) (fun a => hvη a.val)
  obtain ⟨y, hyfair, hycross, hyout, hycost, hypool, hycontains, hypositive, hytail, hyzero⟩ :=
    prepare_exchange_allocation w u J cheap k b n H σ x₀
      (fun a z => mul_nonneg (hs a).le (hv a.val z)) hunit hup huout hagree
      (fun _ => rfl) hσ husep (Nat.le_ceil _) hx₀ hpool₀
  let F := MixedExchange.outsidePool J k x₀
  have hFJ (z : G) (hz : z ∈ J) : F z = 0 := by simp [F, MixedExchange.outsidePool, hz]
  have hconserve (z : G) (hz : z ∉ J) : allocated y z + F z = k z := by
    rw [hyout z hz]
    exact MixedExchange.outside_conservation hx₀ z hz
  have hycoin (a : Z) : y a c = 0 := by
    by_contra hn
    have hp := hypositive a c hcJ (Nat.pos_of_ne_zero hn)
    have huc : u a c = 0 := projectedUnit_eq_zero_of_price_zero _ _ (hzc a.val a.property)
    rw [huc] at hp
    linarith
  have halloccoin : allocated y c = 0 := by simp [allocated, hycoin]
  have hsmall (z : G) (hz : z ∉ J) : k z ≤ A₁ - 1 := by
    have hnot : ¬ A₁ ≤ k z := by intro h; exact hz (by simp [J, h])
    omega
  have hytype (z : G) (hzc' : z ≠ c) : allocated y z ≤ A₁ - 1 := by
    by_cases hz : z ∈ J
    · exact (hycost z hz).trans hbudget
    · have hs' := hconserve z hz
      have hk' := hsmall z hz
      omega
  have hystock : allocated y ≤ k := by
    intro z
    by_cases hz : z ∈ J
    · by_cases hzc' : z = c
      · subst z; simp [halloccoin]
      · have hbig : A₁ ≤ k z := by
          have := (Finset.mem_filter.mp hz).2
          exact this.resolve_left hzc'
        exact (hytype z hzc').trans (by omega)
    · exact (Nat.le_add_right (allocated y z) (F z)).trans_eq (hconserve z hz)
  have hyscale (a : Z) (X : G → ℕ) : util (w a) X = projectionScale (vZ a) J * util (vZ a) X :=
    util_row_scale _ _ _
  have hyfairZ : EFX vZ y := (efx_row_scale_iff vZ (fun a => projectionScale (vZ a) J) hs y).mp hyfair
  have hycrossZ (a i : Z) (hai : u a ≠ u i) : util (vZ a) (y i) ≤ util (vZ a) (y a) := by
    have h := hycross a i hai
    rw [hyscale, hyscale] at h
    exact (mul_le_mul_iff_of_pos_left (hs a)).mp h
  let d : G → ℕ := fun z => Fintype.card {a : A // 0 < v a z}
  let rem : G → ℕ := fun z => k z - allocated y z
  let budget : G → ℕ := fun z => if z ∈ J ∧ z ≠ c then rem z / d z else 0
  let R := positiveRounds v budget
  let RZ : Z → G → ℕ := fun a => R a.val
  let tail : G → ℕ := fun z => if z ∈ J ∧ z ≠ c then rem z % d z else 0
  let smallTail : G → ℕ := fun z => if 0 < d z then tail z else 0
  have hd (z : G) : d z ≤ n := Fintype.card_subtype_le _
  have hdzero (z : G) (hz : d z = 0) (a : A) : v a z = 0 := by
    have hno : ¬ 0 < v a z := by
      intro hp
      have hcard : 0 < d z := Fintype.card_pos_iff.mpr ⟨⟨a, hp⟩⟩
      omega
    exact le_antisymm (not_lt.mp hno) (hv a z)
  have htailJ (z : G) (hz : z ∉ J) : tail z = 0 := by simp [tail, hz]
  have hsmallTailJ (z : G) (hz : z ∉ (J : Set G)) : smallTail z = 0 := by simp [smallTail, htailJ z hz]
  have hsmallTailBound (z : G) : smallTail z ≤ n := by
    by_cases hp : 0 < d z
    · simp only [smallTail, ite_eq_left hp]
      by_cases hz : z ∈ J ∧ z ≠ c
      · have hh : tail z < d z := by simpa [tail, hz] using Nat.mod_lt (rem z) hp
        exact hh.le.trans (hd z)
      · simp [tail, hz]
    · simp [smallTail, hp]
  have htailutil (a : A) : util (v a) tail = util (v a) smallTail := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases hp : 0 < d z
    · simp [smallTail, hp]
    · have hd0 : d z = 0 := by omega
      simp [hdzero z hd0 a]
  have hRsupport (a : Z) (z : G) (hz : 0 < RZ a z) : z ∈ (J : Set G) ∧ 0 < vZ a z := by
    have hp : 0 < vZ a z := by
      by_contra hn
      change ¬0 < v a.val z at hn
      simp [RZ, R, positiveRounds, hn] at hz
    have hzJ : z ∈ J := by
      by_contra hn
      simp [RZ, R, positiveRounds, budget, hn] at hz
    exact ⟨hzJ, hp⟩
  have hRshare (a i : Z) (hai : u a = u i) : RZ a = RZ i := by
    ext z
    by_cases hz : z ∈ J
    · have ha : (0 < vZ a z) ↔ 0 < u a z := by
        change (0 < vZ a z) ↔ 0 < projectedUnit (vZ a) J z
        rw [projectedUnit_agree hz]
        exact (mul_pos_iff_of_pos_left (hs a)).symm
      have hi : (0 < vZ i z) ↔ 0 < u i z := by
        change (0 < vZ i z) ↔ 0 < projectedUnit (vZ i) J z
        rw [projectedUnit_agree hz]
        exact (mul_pos_iff_of_pos_left (hs i)).symm
      change (if 0 < vZ a z then budget z else 0) = if 0 < vZ i z then budget z else 0
      simp only [ha, hi, hai]
    · simp [RZ, R, positiveRounds, budget, hz]
  have hRfair := positiveRounds_ef hv budget
  have hZfair : EFX vZ (fun a => y a + RZ a) :=
    efx_add_classwise_positive_rounds vZ u J (fun a => projectionScale (vZ a) J) y RZ
      (fun a => hv a.val) hs (fun a z hz => projectedUnit_agree hz) huout hyfairZ hycrossZ
      hycontains (fun a i => hRfair a.val i.val) hRsupport hRshare
  let B := (t - 1) * (A₁ - 1)
  have hyitems (a : Z) : (∑ z, y a z) ≤ B := by
    rw [← Finset.sum_erase_add _ (fun z => y a z) (Finset.mem_univ c), hycoin, add_zero]
    calc
      _ ≤ ∑ _z ∈ Finset.univ.erase c, (A₁ - 1) := by
        apply Finset.sum_le_sum
        intro z hz
        exact (Finset.single_le_sum (fun a _ => Nat.zero_le (y a z)) (Finset.mem_univ a)).trans
          (hytype z (Finset.ne_of_mem_erase hz))
      _ = B := by simp [B, t]
  have hyvalue (a : Z) : util (v p) (y a) ≤ B := by
    calc
      _ ≤ ∑ z, (y a z : ℝ) := by
        apply Finset.sum_le_sum
        intro z _
        simpa using mul_le_mul_of_nonneg_right (hv1 p z) (Nat.cast_nonneg (y a z) : (0 : ℝ) ≤ y a z)
      _ ≤ B := by exact_mod_cast hyitems a
  have hcoinvalue : (B : ℝ) ≤ v p c * k c := by
    have hc : (B : ℝ) / η ≤ mixedSingleM n t η σ := Nat.le_ceil _
    have hk' : (mixedSingleM n t η σ : ℝ) ≤ k c := by exact_mod_cast hk
    have hp := (div_le_iff₀ hη).mp (hc.trans hk')
    have hm := mul_le_mul_of_nonneg_right (hvη p c hpc) (Nat.cast_nonneg (k c) : (0 : ℝ) ≤ k c)
    nlinarith
  let Pbundle : G → ℕ := F + tail + Pi.single c (k c)
  have hPprefer (a : Z) : util (v p) (y a) ≤ util (v p) Pbundle := by
    have hF0 : 0 ≤ util (v p) F := Finset.sum_nonneg fun z _ => mul_nonneg (hv p z) (Nat.cast_nonneg _)
    have htail0 : 0 ≤ util (v p) tail := Finset.sum_nonneg fun z _ => mul_nonneg (hv p z) (Nat.cast_nonneg _)
    simp only [Pbundle, util_add, util_single]
    linarith [hyvalue a]
  have hZprefer (a : Z) : util (vZ a) Pbundle ≤ util (vZ a) (y a) := by
    have ht := hytail a smallTail hsmallTailJ hsmallTailBound
    rw [hyscale, hyscale] at ht
    have hp := (mul_le_mul_iff_of_pos_left (hs a)).mp ht
    change util (vZ a) (F + smallTail) ≤ util (vZ a) (y a) at hp
    have hvc : vZ a c = 0 := hzc a.val a.property
    simp only [Pbundle, util_add, util_single, hvc, zero_mul, add_zero]
    rw [show util (vZ a) tail = util (vZ a) smallTail from htailutil a.val]
    simpa only [util_add] using hp
  let base : A → G → ℕ := fun a => if ha : a = p then Pbundle else y ⟨a, ha⟩
  let X : A → G → ℕ := fun a => base a + R a
  refine ⟨X, ?_, ?_⟩
  · intro z
    have hbase : (∑ a, base a z) = Pbundle z + allocated y z := by
      rw [← Finset.sum_erase_add _ (fun a => base a z) (Finset.mem_univ p)]
      have hsum : (∑ a ∈ Finset.univ.erase p, base a z) = allocated y z := by
        rw [Finset.sum_subtype (Finset.univ.erase p) (p := fun a : A => a ≠ p) (by intro a; simp)]
        apply Finset.sum_congr rfl
        intro a _
        simp [base, a.property]
      rw [hsum]
      simp [base, Nat.add_comm]
    change (∑ a, (base a z + R a z)) = k z
    rw [Finset.sum_add_distrib, hbase, positiveRounds_complete v budget z]
    change Pbundle z + allocated y z + d z * budget z = k z
    by_cases hz : z ∈ J
    · by_cases hzc' : z = c
      · subst z
        simp [Pbundle, hFJ c hcJ, tail, budget, halloccoin]
      · have hmod := Nat.div_add_mod (rem z) (d z)
        have hrem : rem z + allocated y z = k z := Nat.sub_add_cancel (hystock z)
        simp only [Pbundle, Pi.add_apply, hFJ z hz, Pi.single_apply, if_neg hzc', add_zero,
          tail, budget, if_pos (show z ∈ J ∧ z ≠ c from ⟨hz, hzc'⟩), zero_add]
        omega
    · have hzc' : z ≠ c := by intro he; subst z; exact hz hcJ
      have hf := hconserve z hz
      simp [Pbundle, tail, budget, hz, Pi.single_apply, hzc']
      omega
  · intro a i z hz
    by_cases ha : a = p
    · subst a
      by_cases hi : i = p
      · subst i
        exact sub_le_self _ (hv p z)
      · have hp := hPprefer (⟨i, hi⟩ : Z)
        have hr := hRfair p i
        have hc : util (v p) (X i) ≤ util (v p) (X p) := by
          simpa [X, base, hi, util_add] using add_le_add hp hr
        exact (sub_le_self _ (hv p z)).trans hc
    · by_cases hi : i = p
      · subst i
        have hp := hZprefer (⟨a, ha⟩ : Z)
        have hr := hRfair a p
        have hc : util (v a) (X p) ≤ util (v a) (X a) := by
          simpa [X, base, ha, util_add] using add_le_add hp hr
        exact (sub_le_self _ (hv a z)).trans hc
      · simpa [X, base, ha, hi, RZ, vZ] using
          hZfair (⟨a, ha⟩ : Z) (⟨i, hi⟩ : Z) z (by simpa [X, base, hi, RZ] using hz)

theorem single_positive_coin_threshold (v : A → G → ℝ) (c : G) (p : A) (η σ : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (hvη : ∀ a z, 0 < v a z → η ≤ v a z)
    (hpc : 0 < v p c) (hzc : ∀ a, a ≠ p → v a c = 0)
    (hsep : MixedSeparated v c σ) :
    ∃ M : ℕ, (M : ℝ) ≤ 131 * (Fintype.card A : ℝ) ^ 2 * Fintype.card G / (η ^ 2 * σ) ∧
      ∀ k, M ≤ k c → FeasibleEFX v k := by
  refine ⟨mixedSingleM (Fintype.card A) (Fintype.card G) η σ, ?_, ?_⟩
  · exact mixedSingleM_le_polynomial (Fintype.card_pos_iff.mpr ⟨p⟩)
      (Fintype.card_pos_iff.mpr ⟨c⟩) hη hη1 hσ hσ1
  · intro k hk
    exact feasibleEFX_single_positive_coin v c p η σ hη hη1 hσ hσ1 hv hv1 hvη hpc hzc hsep k hk

theorem feasibleEFX_single_positive_coin_rat (v : A → G → ℝ) (c : G) (p : A) (η σ : ℚ)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (hvη : ∀ a z, 0 < v a z → (η : ℝ) ≤ v a z)
    (hpc : 0 < v p c) (hzc : ∀ a, a ≠ p → v a c = 0)
    (hsep : MixedSeparated v c (σ : ℝ)) (k : G → ℕ)
    (hk : rationalMixedSingleM (Fintype.card A) (Fintype.card G) η σ ≤ k c) :
    FeasibleEFX v k := by
  apply feasibleEFX_single_positive_coin v c p (η : ℝ) (σ : ℝ)
    (by exact_mod_cast hη) (by exact_mod_cast hη1) (by exact_mod_cast hσ)
    (by exact_mod_cast hσ1) hv hv1 hvη hpc hzc hsep k
  simpa only [mixedSingleM_rat] using hk

end FairInventories
