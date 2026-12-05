import FairInventories.MixedAgentMenus
import FairInventories.MixedNormalization

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

theorem sum_unit_nonnegative_ge_one (u : G → ℝ) (hu : u ⬝ᵥ u = 1)
    (hupos : ∀ z, 0 ≤ u z) : (1 : ℝ) ≤ ∑ z, u z := by
  calc
    (1 : ℝ) = ∑ z, u z * u z := hu.symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      have hmax := abs_coord_le_one_of_dot_self_eq_one hu z
      have hn := hupos z
      rw [abs_of_nonneg hn] at hmax
      nlinarith

/-- Prepare the agents who ignore a coin: their exchange witnesses, separating
menus, and coordinate cover give EFX before full rounds and the coin recipient's tail. -/
theorem prepare_exchange_allocation (w u : A → G → ℝ) (J : Set G) (h : A → Option G)
    (k : G → ℕ) (b n H : ℕ) (σ : ℝ) (x : A → G → ℕ)
    (hw : ∀ a z, 0 ≤ w a z) (hu : ∀ a, u a ≠ 0 → u a ⬝ᵥ u a = 1)
    (hupos : ∀ a z, 0 ≤ u a z) (hout : ∀ a z, z ∉ J → u a z = 0)
    (hagree : ∀ a z, z ∈ J → w a z = u a z)
    (hcheap : ∀ a, h a = cheapestPositive (u a))
    (hσ : 0 < σ)
    (hsep : ∀ a i, u a ≠ 0 → u i ≠ 0 → u a ≠ u i → σ ^ 2 ≤ 1 - u a ⬝ᵥ u i)
    (hH : Real.sqrt 2 * ((b : ℝ) + 2) / σ ≤ H)
    (hx : MixedExchange.Admissible w u h J k b x)
    (hpool : ∀ a, util (w a) (MixedExchange.outsidePool J k x) ≤ util (w a) (x a)) :
    ∃ y : A → G → ℕ, EFX w y ∧
      (∀ a i, u a ≠ u i → util (w a) (y i) ≤ util (w a) (y a)) ∧
      (∀ z ∉ J, allocated y z = allocated x z) ∧
      (∀ z ∈ J, allocated y z ≤
        Fintype.card A * b + 2 * Fintype.card A ^ 2 * H + Fintype.card A * (n + b)) ∧
      (∀ a, util (w a) (MixedExchange.outsidePool J k x) ≤ util (w a) (y a)) ∧
      (∀ a c, h a = some c → 0 < y a c) ∧
      (∀ a z, z ∈ J → 0 < y a z → 0 < u a z) ∧
      (∀ a t, (∀ z ∉ J, t z = 0) → (∀ z, t z ≤ n) →
        util (w a) (MixedExchange.outsidePool J k x + t) ≤ util (w a) (y a)) ∧
      ∀ a, h a = none → ∀ z ∈ J, y a z = 0 := by
  classical
  have hH' : Real.sqrt 2 * (((b : ℝ) + 1) + 1) / σ ≤ H := by
    have he : (b : ℝ) + 1 + 1 = (b : ℝ) + 2 := by ring
    rw [he]
    exact hH
  obtain ⟨s, hsshare, hszero, hspos, hsgap, hsbound, hscost⟩ :=
    exists_agent_separating_menu u ((b : ℝ) + 1) σ H hu hupos (by positivity) hσ hsep hH'
  let r := positiveRounds u (fun _ => n + b)
  let e : A → G → ℕ := fun a => s a + r a
  let y : A → G → ℕ := fun a => x a + e a
  have hnone (a : A) : h a = none ↔ u a = 0 := by
    rw [hcheap a, cheapestPositive_none_iff]
    constructor
    · intro hz
      ext z
      exact le_antisymm (hz z) (hupos a z)
    · intro hz z
      simp [hz]
  have hepos (a : A) (z : G) (hz : 0 < e a z) : 0 < u a z := by
    by_cases hs : 0 < s a z
    · exact hspos a z hs
    · have hr : 0 < r a z := by change 0 < s a z + r a z at hz; omega
      by_contra hn
      simp [r, positiveRounds, hn] at hr
  have hein (a : A) (z : G) (hz : 0 < e a z) : z ∈ J := by
    by_contra houtz
    have hp := hepos a z hz
    rw [hout a z houtz] at hp
    linarith
  have heout (a : A) (z : G) (hz : z ∉ J) : e a z = 0 := by
    by_contra hn
    have hp : 0 < e a z := Nat.pos_of_ne_zero hn
    exact hz (hein a z hp)
  have heutil (a i : A) : util (w a) (e i) = util (u a) (e i) :=
    util_eq_on_positive_support _ _ _ (fun z hz => hagree a z (hein i z hz))
  have hesutil (a i : A) : util (w a) (s i) = util (u a) (s i) := by
    apply util_eq_on_positive_support
    intro z hz
    apply hagree a z
    apply hein i z
    change 0 < s i z + r i z
    omega
  have herutil (a i : A) : util (w a) (r i) = util (u a) (r i) := by
    apply util_eq_on_positive_support
    intro z hz
    apply hagree a z
    apply hein i z
    change 0 < s i z + r i z
    omega
  have heshare (a i : A) (hai : u a = u i) : e a = e i := by
    rw [show e a = s a + r a from rfl, show e i = s i + r i from rfl, hsshare a i hai]
    congr 1
    ext z
    simp [r, positiveRounds, hai]
  have hezero (a : A) (ha : u a = 0) : e a = 0 := by
    have hrzero : r a = 0 := by
      ext z
      simp [r, positiveRounds, ha]
    simp [e, hszero a ha, hrzero]
  have hrvalue (a : A) : util (u a) (r a) = ((n + b : ℕ) : ℝ) * ∑ z, u a z := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : 0 < u a z
    · simp [r, positiveRounds, hz, mul_comm]
    · have hzero : u a z = 0 := le_antisymm (not_lt.mp hz) (hupos a z)
      simp [hzero]
  have hegain (a : A) (ha : u a ≠ 0) : (b : ℝ) ≤ util (w a) (e a) := by
    rw [heutil, show e a = s a + r a from rfl, util_add, hrvalue]
    have hs0 : 0 ≤ util (u a) (s a) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hupos a z) (Nat.cast_nonneg _)
    have hsum := sum_unit_nonnegative_ge_one (u a) (hu a ha) (hupos a)
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (n + b : ℕ))
    push_cast at hm
    push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  have heclass : MixedExchange.ClassEFX w u y := by
    apply MixedExchange.classEFX_add_of_new_prices hx.2.2.1 heshare
    intro a i hai z hz
    have huz := hepos a z hz
    have ha : h a ≠ none := by
      intro hn
      rw [(hnone a).mp hn] at huz
      simp at huz
    obtain ⟨c, hac⟩ := Option.ne_none_iff_exists'.mp ha
    have hic : h i = some c := by rw [hcheap i, ← hai, ← hcheap a, hac]
    have hi := hx.2.1 i
    rw [hic] at hi
    have hdel := hx.2.2.1 a i hai c hi.1
    have hp := cheapestPositive_spec (by simpa [hcheap a] using hac)
    have hcJ : c ∈ J := by
      by_contra hn
      rw [hout a c hn] at hp
      simp at hp
    have hzJ := hein a z hz
    rw [hagree a c hcJ] at hdel
    have hmin := hp.2 z huz
    rw [hagree a z hzJ]
    linarith
  have hrEF : EF u r := positiveRounds_ef hupos _
  have hcross : ∀ a i, u a ≠ u i → util (w a) (y i) ≤ util (w a) (y a) := by
    intro a i hai
    simp only [y, util_add]
    by_cases ha : u a = 0
    · have hi : u i ≠ 0 := by intro hi; exact hai (ha.trans hi.symm)
      have hz := hx.2.2.2.2 a ((hnone a).mpr ha) i (by simpa [hnone] using hi)
      rw [heutil, heutil, ha]
      simpa [util] using hz
    · have hgap := hx.2.2.2.1 a (by simpa [hnone] using ha) i
      by_cases hi : u i = 0
      · rw [hezero i hi, util_zero]
        have hg := hegain a ha
        linarith
      · have hsepAI := hsgap a i ha hi hai
        have hr := hrEF a i
        simp only [e, util_add, heutil, hesutil, herutil]
        linarith
  have hfair : EFX w y := by
    intro a i z hz
    by_cases hai : u a = u i
    · exact heclass a i hai z hz
    · exact (sub_le_self _ (hw a z)).trans (hcross a i hai)
  refine ⟨y, hfair, hcross, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp [allocated, y, Pi.add_apply, heout _ z hz]
  · intro z hz
    have hxstock := MixedExchange.payment_stock_le hx z hz
    have hsc := hscost z
    have hrc : (∑ a, r a z) ≤ Fintype.card A * (n + b) := by
      calc
        _ ≤ ∑ _a : A, (n + b) := by
          apply Finset.sum_le_sum
          intro a _
          simp only [r, positiveRounds]
          split_ifs <;> omega
        _ = _ := by simp
    simp only [allocated, y, e, Pi.add_apply, Finset.sum_add_distrib] at *
    omega
  · intro a
    have ho := hpool a
    have he0 : 0 ≤ util (w a) (e a) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hw a z) (Nat.cast_nonneg _)
    simpa only [y, util_add] using ho.trans (le_add_of_nonneg_right he0)
  · intro a c hc
    have hs := hx.2.1 a
    rw [hc] at hs
    have hp : 0 < x a c := hs.1
    change 0 < x a c + e a c
    omega
  · intro a z hz hzy
    by_cases he : 0 < e a z
    · exact hepos a z he
    · have hxp : 0 < x a z := by change 0 < x a z + e a z at hzy; omega
      have hs := hx.2.1 a
      cases hh : h a with
      | none =>
        simp only [hh, MixedExchange.PaymentShape] at hs
        rw [hs z hz] at hxp
        omega
      | some c =>
        simp only [hh, MixedExchange.PaymentShape] at hs
        have hzc : z = c := by
          by_contra hn
          rw [hs.2.2 z hz hn] at hxp
          omega
        subst z
        exact (cheapestPositive_spec (by rw [← hcheap a]; exact hh)).1
  · intro a t htout htbound
    have htutil : util (w a) t = util (u a) t := by
      apply util_eq_on_positive_support
      intro z hz
      apply hagree a z
      by_contra hn
      rw [htout z hn] at hz
      omega
    have htr : util (u a) t ≤ util (u a) (r a) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : 0 < u a z
      · simp only [r, positiveRounds, ite_eq_left hz]
        apply mul_le_mul_of_nonneg_left _ hz.le
        exact_mod_cast (show t z ≤ n + b by have := htbound z; omega)
      · have huz : u a z = 0 := le_antisymm (not_lt.mp hz) (hupos a z)
        simp [huz]
    rw [← herutil a a, ← htutil] at htr
    have hp := hpool a
    have hs0 : 0 ≤ util (w a) (s a) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hw a z) (Nat.cast_nonneg _)
    simp only [y, e, util_add]
    linarith
  · intro a ha z hz
    have hs := hx.2.1 a
    rw [ha] at hs
    have he := hezero a ((hnone a).mp ha)
    simp [y, he, hs z hz]

end FairInventories
