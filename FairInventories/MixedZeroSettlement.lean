import FairInventories.MixedSeed
import FairInventories.MixedAgentMenus
import FairInventories.MixedPreparation

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

noncomputable def zeroRemainderCorrection (u : A → G → ℝ) (sink : A)
    (award tail : G → ℕ) : A → G → ℕ := by
  classical
  exact fun a => positiveRounds u award a + if a = sink then tail else 0

set_option maxHeartbeats 800000 in
theorem settle_zero_projection_with_menu (v u : A → G → ℝ) (J : Set G) (x : A → G → ℕ)
    (sink : A) (award tail : G → ℕ) (m : A → G → ℕ) (b : ℕ)
    (hv : ∀ a z, 0 ≤ v a z) (hupos : ∀ a z, 0 ≤ u a z)
    (hu : ∀ a, u a ≠ 0 → u a ⬝ᵥ u a = 1)
    (hout : ∀ a z, z ∉ J → u a z = 0)
    (hagree : ∀ a z, z ∈ J → v a z = u a z)
    (hmshare : ∀ a i, u a = u i → m a = m i)
    (hmzero : ∀ a, u a = 0 → m a = 0)
    (hmpositive : ∀ a z, 0 < m a z → 0 < u a z)
    (hmgap : ∀ a i, u a ≠ 0 → u i ≠ 0 → u a ≠ u i →
      2 * ((b : ℝ) + 1) ≤ util (u a) (m a) - util (u a) (m i))
    (hx : MixedSeed v u x b) (hsink : u sink = 0)
    (hunenvied : ∀ a, u a = 0 → util (v a) (x sink) ≤ util (v a) (x a))
    (hstockout : ∀ z ∉ J, award z = 0 ∧ tail z = 0)
    (haward : ∀ a z, 0 < u a z → tail z + b + 1 ≤ award z) :
    let y := fun a => x a + m a + zeroRemainderCorrection u sink award tail a
    EFX v y ∧ MixedSeed v u y b ∧
      (∀ a i, u a ≠ u i → util (v a) (y i) ≤ util (v a) (y a)) ∧
      ∀ a, util (v a) (x a) ≤ util (v a) (y a) := by
  classical
  have hminside (a : A) (z : G) (hz : 0 < m a z) : z ∈ J := by
    by_contra hn
    have hp := hmpositive a z hz
    rw [hout a z hn] at hp
    linarith
  have hmout (a : A) (z : G) (hz : z ∉ J) : m a z = 0 := by
    by_contra hn
    exact hz (hminside a z (Nat.pos_of_ne_zero hn))
  have hmutil (a i : A) : util (v a) (m i) = util (u a) (m i) :=
    util_eq_on_positive_support _ _ _ (fun z hz => hagree a z (hminside i z hz))
  have hmEF : EF v m := by
    intro a i
    rw [hmutil, hmutil]
    by_cases hai : u a = u i
    · rw [hmshare a i hai]
    by_cases ha : u a = 0
    · simp [ha, util]
    by_cases hi : u i = 0
    · rw [hmzero i hi, util_zero]
      exact Finset.sum_nonneg fun z _ => mul_nonneg (hupos a z) (Nat.cast_nonneg _)
    have hg := hmgap a i ha hi hai
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    linarith
  let z : A → G → ℕ := fun a => x a + m a
  have hzseed : MixedSeed v u z b := hx.add_common_positive hmEF hmshare hmpositive
  let r := zeroRemainderCorrection u sink award tail
  have hrouter (a : A) (j : G) (hj : j ∉ J) : r a j = 0 := by
    have hst := hstockout j hj
    by_cases ha : a = sink <;> simp [r, zeroRemainderCorrection, positiveRounds, ha, hst.1, hst.2]
  have hrutil (a i : A) : util (v a) (r i) = util (u a) (r i) := by
    apply util_eq_on_positive_support
    intro j hj
    apply hagree a j
    by_contra hn
    rw [hrouter i j hn] at hj
    omega
  have hractive (a : A) (ha : u a ≠ 0) : r a = positiveRounds u award a := by
    have hne : a ≠ sink := by intro he; subst a; exact ha hsink
    simp [r, zeroRemainderCorrection, hne]
  have hrzero (i : A) (hi : u i = 0) (j : G) : r i j ≤ tail j := by
    simp only [r, zeroRemainderCorrection, positiveRounds, hi, Pi.zero_apply, lt_self_iff_false,
      ite_false, Pi.add_apply, zero_add]
    split_ifs <;> simp
  have hrshare (a i : A) (hai : u a = u i) (ha : u a ≠ 0) : r a = r i := by
    have hi : u i ≠ 0 := by simpa [← hai] using ha
    rw [hractive a ha, hractive i hi]
    ext j
    simp [positiveRounds, hai]
  have hrownonneg (a i : A) : 0 ≤ util (v a) (r i) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hv a j) (Nat.cast_nonneg _)
  have hrEFactive (a i : A) (ha : u a ≠ 0) (hi : u i ≠ 0) :
      util (v a) (r i) ≤ util (v a) (r a) := by
    rw [hrutil, hrutil, hractive a ha, hractive i hi]
    exact positiveRounds_ef hupos award a i
  have hrzeroUtility (a i : A) (ha : u a = 0) : util (v a) (r i) = 0 := by
    rw [hrutil, ha]
    simp [util]
  have hrmargin (a i : A) (ha : u a ≠ 0) (hi : u i = 0) :
      (b : ℝ) + 1 ≤ util (v a) (r a) - util (v a) (r i) := by
    rw [hrutil, hrutil]
    have hpoint (j : G) : u a j * ((b : ℝ) + 1) ≤ u a j * (r a j : ℝ) - u a j * (r i j : ℝ) := by
      by_cases hp : 0 < u a j
      · have haw := haward a j hp
        have hri := hrzero i hi j
        have hra : r a j = award j := by simp [hractive a ha, positiveRounds, hp]
        rw [hra]
        have hcount : ((r i j : ℕ) : ℝ) + (b : ℝ) + 1 ≤ award j := by
          exact_mod_cast (show r i j + b + 1 ≤ award j by omega)
        nlinarith
      · have hz : u a j = 0 := le_antisymm (not_lt.mp hp) (hupos a j)
        simp [hz]
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpoint j)
    have hunit := sum_unit_nonnegative_ge_one (u a) (hu a ha) (hupos a)
    simp only [← Finset.sum_mul, Finset.sum_sub_distrib] at hsum
    have hmul := mul_le_mul_of_nonneg_right hunit (by positivity : (0 : ℝ) ≤ (b : ℝ) + 1)
    change (b : ℝ) + 1 ≤ _
    unfold util
    linarith
  let y : A → G → ℕ := fun a => z a + r a
  have hclass : MixedExchange.ClassEFX v u y := by
    intro a i hai j hj
    by_cases ha : u a = 0
    · have hi : u i = 0 := hai.symm.trans ha
      have hyutil (i : A) : util (v a) (y i) = util (v a) (z i) := by
        change util (v a) (z i + r i) = _
        rw [util_add, hrzeroUtility a i ha, add_zero]
      rw [hyutil i, hyutil a]
      by_cases hold : 0 < z i j
      · exact hzseed.classEFX a i hai j hold
      · have hrj : 0 < r i j := by change 0 < z i j + r i j at hj; omega
        have hisink : i = sink := by
          by_contra hn
          simp [r, zeroRemainderCorrection, positiveRounds, hi, hn] at hrj
        have hjJ : j ∈ J := by
          by_contra hn
          rw [hrouter i j hn] at hrj
          omega
        have hvj : v a j = 0 := by rw [hagree a j hjJ, ha]; rfl
        have huz := hunenvied a ha
        have hmA := hmzero a ha
        have hmS := hmzero sink hsink
        rw [hvj, sub_zero, hisink]
        simpa [z, hmA, hmS] using huz
    · have hi : u i ≠ 0 := by simpa [← hai] using ha
      have hri : r i = r a := (hrshare a i hai ha).symm
      simp only [y, util_add, hri]
      by_cases hold : 0 < z i j
      · have he := hzseed.classEFX a i hai j hold
        linarith
      · have hrj : 0 < r a j := by change 0 < z i j + r i j at hj; rw [hri] at hj; omega
        have hupj : 0 < u a j := by
          rw [hractive a ha] at hrj
          by_contra hn
          simp [positiveRounds, hn] at hrj
        have he := hzseed.classGap a i hai j hupj
        linarith
  have hcross (a i : A) (hai : u a ≠ u i) : util (v a) (y i) ≤ util (v a) (y a) := by
    by_cases ha : u a = 0
    · have hi : u i ≠ 0 := by intro hi; exact hai (ha.trans hi.symm)
      have he := hzseed.zeroEF a ha i hi
      simpa [y, util_add, hrzeroUtility a i ha, hrzeroUtility a a ha] using he
    · by_cases hi : u i = 0
      · have hgap := hx.activeGap a ha i
        have hm0 := hmzero i hi
        have hmn : 0 ≤ util (v a) (m a) :=
          Finset.sum_nonneg fun j _ => mul_nonneg (hv a j) (Nat.cast_nonneg _)
        have hr := hrmargin a i ha hi
        simp only [y, z, util_add, hm0, util_zero]
        linarith
      · have hgap := hx.activeGap a ha i
        have hm := hmgap a i ha hi hai
        have hr := hrEFactive a i ha hi
        simp only [y, z, util_add, hmutil]
        linarith
  have hfair : EFX v y := by
    intro a i j hj
    by_cases hai : u a = u i
    · exact hclass a i hai j hj
    · exact (sub_le_self _ (hv a j)).trans (hcross a i hai)
  have hseed : MixedSeed v u y b := by
    refine ⟨hclass, ?_, ?_, ?_⟩
    · intro a i hai j hupj
      have ha : u a ≠ 0 := by intro hn; simp [hn] at hupj
      have hri : r i = r a := (hrshare a i hai ha).symm
      have he := hzseed.classGap a i hai j hupj
      simpa only [y, util_add, hri, add_sub_add_right_eq_sub] using he
    · intro a ha i
      by_cases hai : u a = u i
      · have he := hx.activeGap a ha i
        have hmi := hmshare a i hai
        have hri := hrshare a i hai ha
        simpa only [y, z, util_add, ← hmi, ← hri, add_sub_add_right_eq_sub] using he
      · have he := hcross a i hai
        have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
        linarith
    · intro a ha i hi
      exact hcross a i (by intro he; exact hi (he.symm.trans ha))
  have hbetter (a : A) : util (v a) (x a) ≤ util (v a) (y a) := by
    have hm0 : 0 ≤ util (v a) (m a) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hv a j) (Nat.cast_nonneg _)
    have hr0 := hrownonneg a a
    simp only [y, z, util_add]
    linarith
  change EFX v y ∧ MixedSeed v u y b ∧ _
  exact ⟨hfair, hseed, hcross, hbetter⟩

theorem zeroRemainderCorrection_stock (u : A → G → ℝ) (sink : A) (award tail : G → ℕ) (z : G) :
    allocated (zeroRemainderCorrection u sink award tail) z =
      Fintype.card {a : A // 0 < u a z} * award z + tail z := by
  classical
  have he (a : A) : (if a = sink then tail else 0) z = if a = sink then tail z else 0 := by
    by_cases ha : a = sink <;> simp [ha]
  simp [allocated, zeroRemainderCorrection, positiveRounds, Finset.sum_add_distrib,
    Fintype.card_subtype, Finset.sum_ite, Finset.sum_const, he]

end FairInventories
