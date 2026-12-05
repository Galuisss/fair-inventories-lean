import FairInventories.MixedInitial
import FairInventories.MixedCover
import FairInventories.MixedZeroPermutation
import FairInventories.MixedZeroSettlement
import FairInventories.MixedRichSettlement
import FairInventories.MixedGeneralBudget
import FairInventories.MixedResource

namespace FairInventories

variable {A G P : Type*} [Fintype A] [Fintype G] [Fintype P]

structure MixedZeroCompletionData (v : A → G → ℝ) (c : G) (k : G → ℕ)
    (A₀ L : ℕ) (η : ℝ) (initial : MixedInitialData v c k A₀ L η)
    (S : P → G → ℕ) (d : G → ℕ) where
  x : A → G → ℕ
  E : G → ℕ
  rounds : G → ℕ
  fair : EFX (normalizedProjectionRows v initial.J) x
  seed : MixedSeed (normalizedProjectionRows v initial.J)
    (fun a => projectedUnit (v a) initial.J) x (mixedB η)
  cross : ∀ a i, projectedUnit (v a) initial.J ≠ projectedUnit (v i) initial.J →
    util (normalizedProjectionRows v initial.J a) (x i) ≤
      util (normalizedProjectionRows v initial.J a) (x a)
  better : ∀ a, util (normalizedProjectionRows v initial.J a)
      (initial.seed a + positiveRounds (fun a => projectedUnit (v a) initial.J) (auxiliaryMaximum S) a) ≤
    util (normalizedProjectionRows v initial.J a) (x a)
  ignored : ∀ a z, 0 < E z → v a z = 0
  stock : ∀ z, z ≠ c → allocated x z + allocated S z + initial.F z + E z + d z * rounds z = k z
  bound : ∀ z, allocated x z + E z ≤ mixedEnvelope c initial.J initial.bank initial.seed A₀ z
  rounds_out : ∀ z ∉ initial.J, rounds z = 0
  coin : (∀ a, x a c = 0) ∧ E c = 0 ∧ rounds c = 0

structure MixedZeroMenu (u : A → G → ℝ) (b H : ℕ) where
  m : A → G → ℕ
  share : ∀ a i, u a = u i → m a = m i
  zero : ∀ a, u a = 0 → m a = 0
  positive : ∀ a z, 0 < m a z → 0 < u a z
  gap : ∀ a i, u a ≠ 0 → u i ≠ 0 → u a ≠ u i →
    3 * (b : ℝ) + 1 ≤ util (u a) (m a) - util (u a) (m i)
  cost : ∀ z, allocated m z ≤ 2 * Fintype.card A ^ 2 * H

theorem exists_mixed_zero_menu (u : A → G → ℝ) (b H : ℕ) (σ : ℝ)
    (hu : ∀ a, u a ≠ 0 → u a ⬝ᵥ u a = 1) (hupos : ∀ a z, 0 ≤ u a z)
    (hσ : 0 < σ)
    (hsep : ∀ a i, u a ≠ 0 → u i ≠ 0 → u a ≠ u i → σ ^ 2 ≤ 1 - u a ⬝ᵥ u i)
    (hH : Real.sqrt 2 * (mixedGeneralT b + 1) / σ ≤ H) :
    Nonempty (MixedZeroMenu u b H) := by
  obtain ⟨m, hshare, hzero, hpos, hgap, _, hcost⟩ :=
    exists_agent_separating_menu u (mixedGeneralT b) σ H hu hupos
      (by unfold mixedGeneralT; positivity) hσ hsep hH
  refine ⟨⟨m, hshare, hzero, hpos, ?_, hcost⟩⟩
  intro a i ha hi hai
  have hg := hgap a i ha hi hai
  unfold mixedGeneralT at hg
  linarith

theorem MixedZeroMenu.outside {u : A → G → ℝ} {J : Set G} {b H : ℕ}
    (m : MixedZeroMenu u b H) (hout : ∀ a z, z ∉ J → u a z = 0)
    (a : A) (z : G) (hz : z ∉ J) : m.m a z = 0 := by
  by_contra hn
  have hp := m.positive a z (Nat.pos_of_ne_zero hn)
  rw [hout a z hz] at hp
  linarith

theorem MixedZeroMenu.ef {v u : A → G → ℝ} {J : Set G} {b H : ℕ}
    (m : MixedZeroMenu u b H) (hupos : ∀ a z, 0 ≤ u a z)
    (hout : ∀ a z, z ∉ J → u a z = 0)
    (hagree : ∀ a z, z ∈ J → v a z = u a z) : EF v m.m := by
  have hutil (a i : A) : util (v a) (m.m i) = util (u a) (m.m i) := by
    apply util_eq_on_positive_support
    intro z hz
    apply hagree a z
    by_contra hn
    rw [m.outside hout i z hn] at hz
    omega
  intro a i
  rw [hutil, hutil]
  by_cases hai : u a = u i
  · rw [m.share a i hai]
  by_cases ha : u a = 0
  · simp [ha, util]
  by_cases hi : u i = 0
  · rw [m.zero i hi, util_zero]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hupos a z) (Nat.cast_nonneg _)
  have hg := m.gap a i ha hi hai
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  linarith

set_option maxHeartbeats 2400000 in
theorem complete_mixed_poor [Nonempty A] (v : A → G → ℝ) (c : G) (k : G → ℕ)
    (A₀ L : ℕ) (η : ℝ) (initial : MixedInitialData v c k A₀ L η)
    (S : P → G → ℕ) (d : G → ℕ) (H : ℕ)
    (hv : ∀ a z, 0 ≤ v a z) (hcoin : ∀ a, v a c = 0)
    (hb : 1 ≤ mixedB η)
    (hS : ∀ i z, S i z ≤ 2 * H + mixedB η)
    (hSout : ∀ i z, z ∉ initial.J → S i z = 0)
    (hd : ∀ z ∈ initial.J, z ≠ c → 0 < d z ∧ d z ≤ Fintype.card P + Fintype.card A)
    (hA : 2 * (Fintype.card P + Fintype.card A + Fintype.card A ^ 2) * H +
      (Fintype.card P + Fintype.card A) * mixedB η +
      2 * Fintype.card A * mixedB η + Fintype.card A ^ 2 + Fintype.card P + Fintype.card A ≤ A₀)
    (menu : MixedZeroMenu (fun a => projectedUnit (v a) initial.J) (mixedB η) H)
    (hzero : ∃ a, projectedUnit (v a) initial.J = 0) :
    Nonempty (MixedZeroCompletionData v c k A₀ L η initial S d) := by
  classical
  let J := initial.J
  let b := mixedB η
  let q := Fintype.card A
  let n := Fintype.card P + q
  let w := normalizedProjectionRows v J
  let u : A → G → ℝ := fun a => projectedUnit (v a) J
  have hw (a : A) (z : G) : 0 ≤ w a z := mul_nonneg (projectionScale_pos _ _).le (hv a z)
  have hup (a : A) (z : G) : 0 ≤ u a z := projectedUnit_nonneg (hv a) J z
  have hout (a : A) (z : G) (hz : z ∉ (J : Set G)) : u a z = 0 := by
    have hz' : z ∉ J := hz
    simp [u, projectedUnit, hz']
  have hagree (a : A) (z : G) (hz : z ∈ (J : Set G)) : w a z = u a z :=
    (projectedUnit_agree hz).symm
  have huc (a : A) : u a c = 0 := projectedUnit_eq_zero_of_price_zero _ _ (hcoin a)
  let cover := positiveRounds u (auxiliaryMaximum S)
  obtain ⟨hcoverEF, hcoverShare, hcoverPos, _, _⟩ :=
    cover_auxiliary_goods w u (J : Set G) S hup hagree hSout
  let x₀ : A → G → ℕ := fun a => initial.seed a + cover a
  have hseed₀ : MixedSeed w u x₀ b := initial.seed_fair.add_common_positive hcoverEF hcoverShare hcoverPos
  obtain ⟨π, _, hseedπ, hbetterπ, hstockπ, sink, hsink, hunenvied⟩ := hseed₀.unenvied_zero hzero
  let xs : A → G → ℕ := fun a => x₀ (π a)
  have hcoverOut (a : A) (z : G) (hz : z ∉ J) : cover a z = 0 := by
    simp [cover, positiveRounds, hout a z hz]
  have hcoverCoin (a : A) : cover a c = 0 := by simp [cover, positiveRounds, huc]
  have hmOut (a : A) (z : G) (hz : z ∉ J) : menu.m a z = 0 := menu.outside hout a z hz
  have hmCoin (a : A) : menu.m a c = 0 := by
    by_contra hn
    have hp := menu.positive a c (Nat.pos_of_ne_zero hn)
    change 0 < u a c at hp
    rw [huc] at hp
    linarith
  have hxsCoin (a : A) : xs a c = 0 := by simp [xs, x₀, initial.seed_coin, hcoverCoin]
  let base (z : G) := allocated xs z + allocated S z + allocated menu.m z
  let qz (z : G) := Fintype.card {a : A // 0 < u a z}
  have hqz (z : G) : qz z ≤ q := Fintype.card_subtype_le _
  have hmargin (z : G) (hz : z ∈ J) :
      base z + (q ^ 2 + q * b + n) ≤ initial.bank z + A₀ := by
    have hs := initial.seed_stock z hz
    have ha := combined_auxiliary_cost (u := u) hS z
    change allocated S z + allocated cover z ≤ n * (2 * H + b) at ha
    have hm := menu.cost z
    have hp := hstockπ z
    change allocated xs z = allocated x₀ z at hp
    have hsum : allocated x₀ z = allocated initial.seed z + allocated cover z := allocated_add _ _ _
    change base z + _ ≤ _
    dsimp [base]
    rw [hp, hsum]
    dsimp [q, n, b] at *
    nlinarith
  let remaining (z : G) := k z - base z
  have hrem (z : G) (hz : z ∈ J) (hzc : z ≠ c) :
      qz z * (qz z + b) ≤ remaining z := by
    have hm := hmargin z hz
    have hr := initial.reserve z hz hzc
    have hq := hqz z
    have hqq : qz z * (qz z + b) ≤ q ^ 2 + q * b := by nlinarith
    dsimp [remaining]
    omega
  have split (z : G) : ∃ award tail rounds : ℕ,
      (z ∈ J ∧ z ≠ c → qz z * award + tail + d z * rounds = remaining z ∧
        qz z * award + tail < qz z * (qz z + b) + d z ∧
        (0 < qz z → tail + b + 1 ≤ award)) ∧
      (¬ (z ∈ J ∧ z ≠ c) → award = 0 ∧ tail = 0 ∧ rounds = 0) := by
    by_cases hz : z ∈ J ∧ z ≠ c
    · obtain ⟨a, t, r, hs⟩ := poor_residue_split (remaining z) (qz z) b (d z) (hd z hz.1 hz.2).1 (hrem z hz.1 hz.2)
      exact ⟨a, t, r, fun _ => hs, fun hn => (hn hz).elim⟩
    · exact ⟨0, 0, 0, fun hn => (hz hn).elim, fun _ => ⟨rfl, rfl, rfl⟩⟩
  choose award tail rounds hsplit using split
  have hsplit0 (z : G) (hz : ¬ (z ∈ J ∧ z ≠ c)) : award z = 0 ∧ tail z = 0 ∧ rounds z = 0 := (hsplit z).2 hz
  have hstockout (z : G) (hz : z ∉ (J : Set G)) : award z = 0 ∧ tail z = 0 :=
    ⟨(hsplit0 z (fun hn => hz hn.1)).1, (hsplit0 z (fun hn => hz hn.1)).2.1⟩
  have haward (a : A) (z : G) (hz : 0 < u a z) : tail z + b + 1 ≤ award z := by
    have hzJ : z ∈ J := by by_contra hn; rw [hout a z hn] at hz; linarith
    have hzc : z ≠ c := by intro he; subst z; rw [huc] at hz; linarith
    have hqpos : 0 < qz z := Fintype.card_pos_iff.mpr ⟨⟨a, hz⟩⟩
    exact ((hsplit z).1 ⟨hzJ, hzc⟩).2.2 hqpos
  have hmgap (a i : A) (ha : u a ≠ 0) (hi : u i ≠ 0) (hai : u a ≠ u i) :
      2 * ((b : ℝ) + 1) ≤ util (u a) (menu.m a) - util (u a) (menu.m i) := by
    have hg := menu.gap a i ha hi hai
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  obtain ⟨hfair, hseed, hcross, hbetter⟩ := settle_zero_projection_with_menu w u (J : Set G) xs
    sink award tail menu.m b hw hup (fun a ha => projectedUnit_self (projectedSize_pos_of_unit_ne_zero ha))
    hout hagree menu.share menu.zero menu.positive hmgap hseedπ hsink hunenvied hstockout haward
  let y : A → G → ℕ := fun a => xs a + menu.m a + zeroRemainderCorrection u sink award tail a
  have hyStock (z : G) : allocated y z + allocated S z = base z + (qz z * award z + tail z) := by
    dsimp [y]
    rw [allocated_add, allocated_add, zeroRemainderCorrection_stock]
    dsimp [base, qz]
    omega
  have hyOut (z : G) (hz : z ∉ J) : allocated y z = allocated initial.seed z := by
    have hs := hsplit0 z (fun hn => hz hn.1)
    have hp := hstockπ z
    have hSzero : allocated S z = 0 := by simp [allocated, hSout _ z hz]
    have hmzero : allocated menu.m z = 0 := by simp [allocated, hmOut _ z hz]
    have hc : allocated cover z = 0 := by simp [allocated, hcoverOut _ z hz]
    have hx0 := allocated_add initial.seed cover z
    have hy := hyStock z
    change allocated xs z = allocated x₀ z at hp
    dsimp [base] at hy
    rw [hs.1, hs.2.1, hSzero, hmzero, hp, hx0, hc] at hy
    omega
  have hyCoin (a : A) : y a c = 0 := by
    have hc := hsplit0 c (by simp)
    by_cases ha : a = sink <;> simp [y, hxsCoin, hmCoin, zeroRemainderCorrection,
      positiveRounds, huc, hc.2.1, ha]
  refine ⟨⟨y, 0, rounds, hfair, hseed, hcross, ?_, ?_, ?_, ?_, ?_, hyCoin, rfl, ?_⟩⟩
  · intro a
    exact (hbetterπ a).trans (hbetter a)
  · intro a z hz; simp at hz
  · intro z hzc
    by_cases hz : z ∈ J
    · have hs := ((hsplit z).1 ⟨hz, hzc⟩).1
      have hm := hmargin z hz
      have hr := initial.reserve z hz hzc
      have hf := initial.F_out z hz
      have hy := hyStock z
      dsimp [remaining] at hs
      simp only [Pi.zero_apply, hf, add_zero]
      omega
    · have hy := hyOut z hz
      have hSzero : allocated S z = 0 := by simp [allocated, hSout _ z hz]
      have hs := hsplit0 z (fun hn => hz hn.1)
      have hc := initial.conservation z hz
      simp only [hy, hSzero, hs.2.2, Pi.zero_apply, Nat.mul_zero, add_zero]
      exact hc
  · intro z
    change allocated y z + 0 ≤ mixedEnvelope c J initial.bank initial.seed A₀ z
    by_cases hzc : z = c
    · subst z; simp [allocated, hyCoin, mixedEnvelope]
    · by_cases hz : z ∈ J
      · have hsplit' := ((hsplit z).1 ⟨hz, hzc⟩).2.1
        have hm := hmargin z hz
        have hy := hyStock z
        have hq := hqz z
        have hdz := (hd z hz hzc).2
        have hqq : qz z * (qz z + b) ≤ q ^ 2 + q * b := by nlinarith
        simp only [Pi.zero_apply, add_zero, mixedEnvelope, ite_eq_right hzc, ite_eq_left hz]
        dsimp [n] at *
        omega
      · simp [hyOut z hz, mixedEnvelope, hzc, hz]
  · intro z hz
    exact (hsplit0 z (fun hn => hz hn.1)).2.2
  · exact (hsplit0 c (by simp)).2.2

set_option maxHeartbeats 3600000 in
theorem complete_mixed_rich [Nonempty A] (v : A → G → ℝ) (c : G) (k : G → ℕ)
    (A₀ L : ℕ) (η : ℝ) (initial : MixedInitialData v c k A₀ L η)
    (S : P → G → ℕ) (d : G → ℕ) (H : ℕ)
    (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (hη : 0 < η) (hvη : ∀ a z, 0 < v a z → η ≤ v a z)
    (hcoin : ∀ a, v a c = 0)
    (hS : ∀ i z, S i z ≤ 2 * H + mixedB η)
    (hSout : ∀ i z, z ∉ initial.J → S i z = 0)
    (hd : ∀ z ∈ initial.J, z ≠ c → 0 < d z ∧ d z ≤ Fintype.card P + Fintype.card A)
    (hA : 2 * (Fintype.card P + Fintype.card A + Fintype.card A ^ 2) * H +
      (Fintype.card P + Fintype.card A) * mixedB η +
      2 * Fintype.card A * mixedB η + Fintype.card A ^ 2 + Fintype.card P + Fintype.card A ≤ A₀)
    (menu : MixedZeroMenu (fun a => projectedUnit (v a) initial.J) (mixedB η) H)
    (hrich : (∀ a, projectedUnit (v a) initial.J ≠ 0) ∧
      EF (normalizedProjectionRows v initial.J) initial.seed ∧
      (∀ a i, projectedUnit (v a) initial.J = projectedUnit (v i) initial.J → initial.seed a = initial.seed i) ∧
      ∀ a z, 0 < initial.seed a z → z ∈ initial.J ∧ 0 < projectedUnit (v a) initial.J z) :
    Nonempty (MixedZeroCompletionData v c k A₀ L η initial S d) := by
  classical
  let J := initial.J
  let b := mixedB η
  let q := Fintype.card A
  let n := Fintype.card P + q
  let w := normalizedProjectionRows v J
  let u : A → G → ℝ := fun a => projectedUnit (v a) J
  have hup (a : A) (z : G) : 0 ≤ u a z := projectedUnit_nonneg (hv a) J z
  have hn (a : A) : u a ≠ 0 := hrich.1 a
  have hout (a : A) (z : G) (hz : z ∉ (J : Set G)) : u a z = 0 := by
    have hz' : z ∉ J := hz
    simp [u, projectedUnit, hz']
  have hagree (a : A) (z : G) (hz : z ∈ (J : Set G)) : w a z = u a z := (projectedUnit_agree hz).symm
  have huc (a : A) : u a c = 0 := projectedUnit_eq_zero_of_price_zero _ _ (hcoin a)
  let I := Set.range u
  letI : Fintype I := Fintype.ofFinite I
  let f (a : A) : I := ⟨u a, ⟨a, rfl⟩⟩
  let rep (i : I) := projectionClassRepresentative v J i
  let r (i : I) := v (rep i)
  have hrep (i : I) : projectedUnit (r i) J = i.val := projectionClassRepresentative_spec v J i
  let scale (a : A) := projectionScale (r (f a)) J
  have hscale (a : A) : 0 < scale a ∧ scale a ≤ b := by
    refine ⟨projectionScale_pos _ _, projectionScale_le_mixedB hη (hv (rep (f a))) (hvη (rep (f a))) ?_⟩
    rw [hrep]
    exact hn a
  have hrel (a : A) (z : G) (hz : z ∈ (J : Set G)) : u a z = scale a * r (f a) z := by
    rw [← projectedUnit_agree hz, hrep]
  have hf (a i : A) (hai : u a = u i) : f a = f i := Subtype.ext hai
  obtain ⟨h, hh⟩ := exists_projection_class_cheapest v J hv hn
  have hcheap (i : I) : cheapestPositive (projectedUnit (r i) J) = some (h i) := by rw [hrep]; exact hh i
  have hcJ (i : I) : h i ∈ (J : Set G) := (projected_cheapest_spec (hcheap i)).1
  have hcp (i : I) : 0 < r i (h i) := (projected_cheapest_spec (hcheap i)).2.1
  have hcmin (i : I) (z : G) (hz : z ∈ (J : Set G)) (hp : 0 < r i z) : r i (h i) ≤ r i z :=
    (projected_cheapest_spec (hcheap i)).2.2 z hz hp
  have hB (i : I) : ⌊1 / r i (h i)⌋₊ ≤ b := cheapest_floor_le_mixedB hη (hvη (rep i)) (hcheap i)
  let cover := positiveRounds u (auxiliaryMaximum S)
  obtain ⟨hcoverEF, hcoverShare, hcoverPos, _, _⟩ := cover_auxiliary_goods w u (J : Set G) S hup hagree hSout
  have hcoverOut (a : A) (z : G) (hz : z ∉ J) : cover a z = 0 := by simp [cover, positiveRounds, hout a z hz]
  have hcoverCoin (a : A) : cover a c = 0 := by simp [cover, positiveRounds, huc]
  have hmOut (a : A) (z : G) (hz : z ∉ J) : menu.m a z = 0 := menu.outside hout a z hz
  have hmCoin (a : A) : menu.m a c = 0 := by
    by_contra hn'
    have hp := menu.positive a c (Nat.pos_of_ne_zero hn')
    change 0 < u a c at hp
    rw [huc] at hp
    linarith
  let initial' : A → G → ℕ := fun a => initial.seed a + cover a + menu.m a
  have hinitOut (a : A) (z : G) (hz : z ∉ J) : initial' a z = 0 := by
    have hs : initial.seed a z = 0 := by
      by_contra he
      exact hz (hrich.2.2.2 a z (Nat.pos_of_ne_zero he)).1
    simp [initial', hs, hcoverOut _ _ hz, hmOut _ _ hz]
  have hinitPos (a : A) (z : G) (hz : 0 < initial' a z) : z ∈ J ∧ 0 < r (f a) z := by
    have hzJ : z ∈ J := by by_contra hn'; rw [hinitOut a z hn'] at hz; omega
    refine ⟨hzJ, ?_⟩
    have hp : 0 < u a z := by
      change 0 < initial.seed a z + cover a z + menu.m a z at hz
      rcases (by omega : 0 < initial.seed a z ∨ 0 < cover a z ∨ 0 < menu.m a z) with hs | hc | hm
      · exact (hrich.2.2.2 a z hs).2
      · exact hcoverPos a z hc
      · exact menu.positive a z hm
    rw [hrel a z hzJ] at hp
    exact (mul_pos_iff_of_pos_left (hscale a).1).mp hp
  have hinitShare (a i : A) (hai : f a = f i) : initial' a = initial' i := by
    have hui : u a = u i := congrArg Subtype.val hai
    have hc : cover a = cover i := hcoverShare a i hui
    simp only [initial', hrich.2.2.1 a i hui, hc, menu.share a i hui]
  have hinitUtil (a i : A) : util (w a) (initial' i) = util (u a) (initial' i) :=
    util_eq_on_positive_support _ _ _ (fun z hz => hagree a z (hinitPos i z hz).1)
  have hseedUtil (a i : A) : util (w a) (initial.seed i) = util (u a) (initial.seed i) :=
    util_eq_on_positive_support _ _ _ (fun z hz => hagree a z (hrich.2.2.2 i z hz).1)
  have hcoverUtil (a i : A) : util (w a) (cover i) = util (u a) (cover i) := by
    apply util_eq_on_positive_support
    intro z hz
    apply hagree a z
    by_contra hn'
    rw [hcoverOut i z hn'] at hz
    omega
  have hmargin (a i : A) (hai : f a ≠ f i) :
      3 * (b : ℝ) + 1 ≤ util (u a) (initial' a) - util (u a) (initial' i) := by
    have hui : u a ≠ u i := fun he => hai (hf a i he)
    have hm := menu.gap a i (hn a) (hn i) hui
    have hs := hrich.2.1 a i
    have hc := hcoverEF a i
    rw [hseedUtil, hseedUtil] at hs
    rw [hcoverUtil, hcoverUtil] at hc
    simp only [initial', util_add]
    linarith
  let reserve := classReserveStock f h (fun i => ⌊1 / r i (h i)⌋₊)
  have hreserve (z : G) : reserve z ≤ q * b := by
    obtain ⟨_, _, _, _, _, _, _, hres, _⟩ := settle_rich_classes u r f scale (J : Set G) h initial' 0 b
      (fun a => projectedUnit_self (projectedSize_pos_of_unit_ne_zero (hn a))) hup hout
      (fun i => hv (rep i)) (fun i => hv1 (rep i)) hscale hrel hf hcJ hcp hcmin hB hinitShare hinitPos hmargin (by simp)
    exact hres z
  let base (z : G) := allocated initial' z + allocated S z + reserve z
  have hresource (z : G) (hz : z ∈ J) : base z + n ≤ initial.bank z + A₀ := by
    have hs := initial.seed_stock z hz
    have ha := combined_auxiliary_cost (u := u) hS z
    change allocated S z + allocated cover z ≤ n * (2 * H + b) at ha
    have hm := menu.cost z
    have hr := hreserve z
    have he : allocated initial' z = allocated initial.seed z + allocated cover z + allocated menu.m z := by
      dsimp [initial']; rw [allocated_add, allocated_add]
    dsimp [base]
    rw [he]
    dsimp [q, n, b] at *
    nlinarith
  let remaining (z : G) := k z - base z
  let stock (z : G) := if z ∈ J ∧ z ≠ c then remaining z % d z else 0
  let rounds (z : G) := if z ∈ J ∧ z ≠ c then remaining z / d z else 0
  have hstockOut (z : G) (hz : z ∉ (J : Set G)) : stock z = 0 := by
    have hz' : z ∉ J := hz
    simp [stock, hz']
  obtain ⟨tail, e, htstock, htpos, htmissing, heBound, hpaystock, _, hfair, hseed, hcross, hbetter⟩ :=
    settle_rich_classes u r f scale (J : Set G) h initial' stock b
      (fun a => projectedUnit_self (projectedSize_pos_of_unit_ne_zero (hn a))) hup hout
      (fun i => hv (rep i)) (fun i => hv1 (rep i)) hscale hrel hf hcJ hcp hcmin hB hinitShare hinitPos hmargin hstockOut
  let pay := classReserveAllocation f h e
  let y : A → G → ℕ := fun a => initial' a + tail a + pay a
  let E (z : G) := stock z - allocated tail z
  have htOut (a : A) (z : G) (hz : z ∉ J) : tail a z = 0 := by
    have hle := (allocated_single_le tail a z).trans (htstock z)
    rw [hstockOut z hz] at hle
    omega
  have hpOut (a : A) (z : G) (hz : z ∉ J) : pay a z = 0 := by
    have hne : z ≠ h (f a) := fun he => hz (he ▸ hcJ (f a))
    simp [pay, classReserveAllocation, Pi.single_apply, hne]
  have hyOut (a : A) (z : G) (hz : z ∉ J) : y a z = 0 := by simp [y, hinitOut _ _ hz, htOut _ _ hz, hpOut _ _ hz]
  have hyUtil (a i : A) : util (w a) (y i) = util (u a) (y i) := by
    apply util_eq_on_positive_support
    intro z hz
    apply hagree a z
    by_contra hn'
    rw [hyOut i z hn'] at hz
    omega
  have hyFair : EFX w y := by
    intro a i z hz
    have hzJ : z ∈ J := by by_contra hn'; rw [hyOut i z hn'] at hz; omega
    rw [hyUtil, hyUtil, hagree a z hzJ]
    exact hfair a i z hz
  have hySeed : MixedSeed w u y b := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a i hai z hz
      rw [hyUtil, hyUtil]
      have hzJ : z ∈ J := by by_contra hn'; rw [hyOut i z hn'] at hz; omega
      rw [hagree a z hzJ]
      exact hseed.classEFX a i hai z hz
    · intro a i hai z hz
      have hzJ : z ∈ J := by by_contra hn'; rw [hout a z hn'] at hz; linarith
      rw [hyUtil, hyUtil, hagree a z hzJ]
      exact hseed.classGap a i hai z hz
    · intro a ha i
      rw [hyUtil, hyUtil]
      exact hseed.activeGap a ha i
    · intro a ha
      exact (hn a ha).elim
  have hyStock (z : G) : allocated y z + allocated S z + E z = base z + stock z := by
    have hp := hpaystock z
    change allocated pay z = reserve z at hp
    have ht := htstock z
    change allocated tail z ≤ stock z at ht
    have he : allocated y z = allocated initial' z + allocated tail z + allocated pay z := by
      dsimp [y]; rw [allocated_add, allocated_add]
    dsimp [E, base]
    rw [he, hp]
    omega
  have hEout (z : G) (hz : z ∉ J) : E z = 0 := by simp [E, hstockOut z hz]
  have hstockc : stock c = 0 := by simp [stock]
  have htc (a : A) : tail a c = 0 := by
    have hl := (allocated_single_le tail a c).trans (htstock c)
    rw [hstockc] at hl
    omega
  have hpc (a : A) : pay a c = 0 := by
    have hn' : c ≠ h (f a) := by
      intro he
      have hp := hcp (f a)
      rw [← he] at hp
      change 0 < v (rep (f a)) c at hp
      rw [hcoin] at hp
      linarith
    simp [pay, classReserveAllocation, Pi.single_apply, hn']
  have hyCoin (a : A) : y a c = 0 := by simp [y, initial', initial.seed_coin, hcoverCoin, hmCoin, htc, hpc]
  refine ⟨⟨y, E, rounds, hyFair, hySeed, ?_, ?_, ?_, ?_, ?_, ?_, hyCoin, ?_, ?_⟩⟩
  · intro a i hai
    rw [hyUtil, hyUtil]
    exact hcross a i (fun he => hai (congrArg Subtype.val he))
  · intro a
    have hmnon : 0 ≤ util (u a) (menu.m a) := Finset.sum_nonneg fun z _ => mul_nonneg (hup a z) (Nat.cast_nonneg _)
    have hb : util (u a) (initial' a) ≤ util (u a) (y a) := hbetter a
    have hbefore : util (w a) (initial.seed a + cover a) = util (u a) (initial.seed a + cover a) := by
      rw [util_add, util_add, hseedUtil, hcoverUtil]
    rw [hbefore, hyUtil]
    rw [show util (u a) (initial' a) = util (u a) (initial.seed a) +
      util (u a) (cover a) + util (u a) (menu.m a) by simp only [initial', util_add]] at hb
    rw [util_add]
    linarith
  · intro a z hz
    have hs : allocated tail z < stock z := by dsimp [E] at hz; omega
    have hrepzero := htmissing z hs a
    have hzJ : z ∈ J := by by_contra hn'; rw [hEout z hn'] at hz; omega
    have hu0 : u a z = 0 := by rw [hrel a z hzJ, hrepzero, mul_zero]
    change projectedUnit (v a) J z = 0 at hu0
    rw [projectedUnit_agree hzJ] at hu0
    exact (mul_eq_zero.mp hu0).resolve_left (projectionScale_pos _ _).ne'
  · intro z hzc
    by_cases hz : z ∈ J
    · have hs := hyStock z
      have hm := hresource z hz
      have hr := initial.reserve z hz hzc
      have hf := initial.F_out z hz
      have hdiv := Nat.div_add_mod (remaining z) (d z)
      simp only [rounds, stock, hz, hzc, ne_eq, not_false_eq_true, and_self, ite_true] at *
      dsimp [remaining] at *
      rw [hf, add_zero]
      omega
    · have hy : allocated y z = 0 := by simp [allocated, hyOut _ z hz]
      have hSzero : allocated S z = 0 := by simp [allocated, hSout _ z hz]
      have hseedzero : allocated initial.seed z = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        by_contra hn'
        exact hz (hrich.2.2.2 a z (Nat.pos_of_ne_zero hn')).1
      have hc := initial.conservation z hz
      simp only [hy, hSzero, hEout z hz, rounds, hz, false_and, ite_false, Nat.mul_zero, add_zero, zero_add]
      omega
  · intro z
    change allocated y z + E z ≤ mixedEnvelope c J initial.bank initial.seed A₀ z
    by_cases hzc : z = c
    · subst z; simp [allocated, hyCoin, E, hstockc, mixedEnvelope]
    · by_cases hz : z ∈ J
      · have hs := hyStock z
        have hm := hresource z hz
        have hdz := hd z hz hzc
        have ht : stock z < d z := by simpa [stock, hz, hzc] using Nat.mod_lt (remaining z) hdz.1
        simp only [mixedEnvelope, ite_eq_right hzc, ite_eq_left hz]
        dsimp [n] at *
        omega
      · have hy : allocated y z = 0 := by simp [allocated, hyOut _ z hz]
        simp [hy, hEout z hz, mixedEnvelope, hzc, hz]
  · intro z hz
    have hz' : z ∉ J := hz
    simp [rounds, hz']
  · simp [E, hstockc]
  · simp [rounds]

theorem exists_mixed_zero_completion [Nonempty A] (v : A → G → ℝ) (c : G) (k : G → ℕ)
    (A₀ L : ℕ) (η : ℝ) (initial : MixedInitialData v c k A₀ L η)
    (S : P → G → ℕ) (d : G → ℕ) (H : ℕ) (σ : ℝ)
    (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (hη : 0 < η) (hη1 : η ≤ 1) (hvη : ∀ a z, 0 < v a z → η ≤ v a z)
    (hcoin : ∀ a, v a c = 0) (hσ : 0 < σ)
    (hsep : ∀ a i, projectedUnit (v a) initial.J ≠ 0 → projectedUnit (v i) initial.J ≠ 0 →
      projectedUnit (v a) initial.J ≠ projectedUnit (v i) initial.J →
      σ ^ 2 ≤ 1 - projectedUnit (v a) initial.J ⬝ᵥ projectedUnit (v i) initial.J)
    (hH : Real.sqrt 2 * (mixedGeneralT (mixedB η) + 1) / σ ≤ H)
    (hS : ∀ i z, S i z ≤ 2 * H + mixedB η)
    (hSout : ∀ i z, z ∉ initial.J → S i z = 0)
    (hd : ∀ z ∈ initial.J, z ≠ c → 0 < d z ∧ d z ≤ Fintype.card P + Fintype.card A)
    (hA : 2 * (Fintype.card P + Fintype.card A + Fintype.card A ^ 2) * H +
      (Fintype.card P + Fintype.card A) * mixedB η +
      2 * Fintype.card A * mixedB η + Fintype.card A ^ 2 + Fintype.card P + Fintype.card A ≤ A₀) :
    Nonempty (MixedZeroCompletionData v c k A₀ L η initial S d) := by
  obtain ⟨menu⟩ := exists_mixed_zero_menu (fun a => projectedUnit (v a) initial.J) (mixedB η) H σ
    (fun a ha => projectedUnit_self (projectedSize_pos_of_unit_ne_zero ha))
    (fun a => projectedUnit_nonneg (hv a) initial.J) hσ hsep hH
  rcases initial.branch with hrich | hzero
  · exact complete_mixed_rich v c k A₀ L η initial S d H hv hv1 hη hvη hcoin hS hSout hd hA menu hrich
  · exact complete_mixed_poor v c k A₀ L η initial S d H hv hcoin (mixedB_one_le hη hη1) hS hSout hd hA menu hzero

end FairInventories
