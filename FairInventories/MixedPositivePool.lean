import FairInventories.MixedAgentMenus
import FairInventories.MixedNormalization
import FairInventories.MixedRounds

namespace FairInventories

theorem coin_pool_rounding {V coin cheap : ℝ} {b : ℕ}
    (hV : 0 ≤ V) (hcoin : 0 < coin) (hcheap : 0 < cheap) (hpay : coin ≤ cheap * b) :
    let d := ⌊V / coin⌋₊
    let e := ⌈(V - (d : ℝ) * coin) / cheap⌉₊
    (d : ℝ) * coin ≤ V ∧ V < ((d : ℝ) + 1) * coin ∧
      e ≤ b ∧ V ≤ (d : ℝ) * coin + (e : ℝ) * cheap ∧
      (d : ℝ) * coin + (e : ℝ) * cheap - V < cheap := by
  intro d e
  have hd0 : (d : ℝ) ≤ V / coin := Nat.floor_le (div_nonneg hV hcoin.le)
  have hd1 : V / coin < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd0' : (d : ℝ) * coin ≤ V := (le_div_iff₀ hcoin).mp hd0
  have hd1' : V < ((d : ℝ) + 1) * coin := (div_lt_iff₀ hcoin).mp hd1
  have hres : 0 ≤ V - (d : ℝ) * coin := by linarith
  have he0 : (V - (d : ℝ) * coin) / cheap ≤ e := Nat.le_ceil _
  have he1 : (e : ℝ) < (V - (d : ℝ) * coin) / cheap + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hres hcheap.le)
  have he0' := (div_le_iff₀ hcheap).mp he0
  have he1' : (e : ℝ) * cheap < V - (d : ℝ) * coin + cheap := by
    have hm := (mul_lt_mul_iff_of_pos_right hcheap).mpr he1
    rw [add_mul, div_mul_cancel₀ _ hcheap.ne', one_mul] at hm
    exact hm
  refine ⟨hd0', hd1', ?_, by linarith, by linarith⟩
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ hcheap).2
  nlinarith

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A]

set_option maxHeartbeats 800000 in
theorem prepare_positive_pool [DecidableEq A] [DecidableEq G]
    (w u : A → G → ℝ) (J : Set G) (c : G) (F : G → ℕ)
    (b H : ℕ) (σ : ℝ) (hb : 1 ≤ b) (hcJ : c ∈ J)
    (hw : ∀ a z, 0 ≤ w a z) (hu : ∀ a, u a ⬝ᵥ u a = 1)
    (hupos : ∀ a z, 0 ≤ u a z) (hout : ∀ a z, z ∉ J → u a z = 0)
    (hagree : ∀ a z, z ∈ J → w a z = u a z) (hcoin : ∀ a, 0 < w a c)
    (hpay : ∀ a z, cheapestPositive (u a) = some z → u a c ≤ u a z * b)
    (hσ : 0 < σ) (hsep : ∀ a i, u a ≠ u i → σ ^ 2 ≤ 1 - u a ⬝ᵥ u i)
    (hH : Real.sqrt 2 * ((b : ℝ) + 2) / σ ≤ H) :
    ∃ (winner : A) (d : ℕ) (S : A → G → ℕ),
      d = ⌊util (w winner) F / w winner c⌋₊ ∧
      (∀ a, util (w a) F / w a c ≤ util (w winner) F / w winner c) ∧
      (∀ a z, S a z ≤ 2 * H + b) ∧ (∀ a z, 0 < S a z → z ∈ J ∧ 0 < u a z) ∧
      (∀ a i, u a = u i → u a ≠ u winner → S a = S i) ∧
      let x := fun a => (if a = winner then F else Pi.single c d) + S a
      EFX w x ∧ (∀ a i, u a ≠ u i → util (w a) (x i) ≤ util (w a) (x a)) ∧
      ∀ a i, u a = u i → ∀ z ∈ J, 0 < w a z →
        util (w a) (x i) - util (w a) (x a) ≤ w a z := by
  classical
  obtain ⟨winner, hwinning⟩ := Finite.exists_max (fun a => util (w a) F / w a c)
  have hnone : cheapestPositive (u winner) ≠ none := by
    intro hn
    have hle := (cheapestPositive_none_iff _).mp hn c
    rw [← hagree winner c hcJ] at hle
    linarith [hcoin winner]
  obtain ⟨h, hcheap⟩ := Option.ne_none_iff_exists'.mp hnone
  have hhpos := (cheapestPositive_spec hcheap).1
  have hhJ : h ∈ J := by by_contra hn; rw [hout winner h hn] at hhpos; linarith
  let d : ℕ := ⌊util (w winner) F / w winner c⌋₊
  let e : ℕ := ⌈(util (w winner) F - (d : ℝ) * w winner c) / w winner h⌉₊
  have hV : 0 ≤ util (w winner) F :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hw winner z) (Nat.cast_nonneg _)
  have hhp : 0 < w winner h := by rw [hagree winner h hhJ]; exact hhpos
  have hcoinpay : w winner c ≤ w winner h * b := by
    rw [hagree winner c hcJ, hagree winner h hhJ]
    exact hpay winner h hcheap
  have ⟨hdlow, hdhigh, heb, hecover, hegap⟩ := coin_pool_rounding hV (hcoin winner) hhp hcoinpay
  change (d : ℝ) * w winner c ≤ _ at hdlow
  change _ < ((d : ℝ) + 1) * w winner c at hdhigh
  change e ≤ b at heb
  change util (w winner) F ≤ (d : ℝ) * w winner c + (e : ℝ) * w winner h at hecover
  change (d : ℝ) * w winner c + (e : ℝ) * w winner h - util (w winner) F < w winner h at hegap
  let correction : A → G → ℕ := fun a => if a ≠ winner ∧ u a = u winner then Pi.single h e else 0
  let base : A → G → ℕ := fun a => if a = winner then F else Pi.single c d + correction a
  have hbasewinner : base winner = F := by simp [base]
  have hrefprice (a : A) (ha : u a = u winner) (z : G) (hz : z ∈ J) : w a z = w winner z := by
    rw [hagree a z hz, hagree winner z hz, ha]
  have hFref (a : A) (ha : u a = u winner) : util (w a) F ≤ util (w winner) F := by
    have hb := hwinning a
    rw [hrefprice a ha c hcJ] at hb
    exact (div_le_div_iff_of_pos_right (hcoin winner)).mp hb
  have hbaseOther (a : A) (ha : a ≠ winner) (i : A) :
      util (w i) (base a) = w i c * d + if u a = u winner then w i h * e else 0 := by
    by_cases huaw : u a = u winner <;> simp [base, ha, correction, huaw, util_add, util_single]
  have hbaseRef (a : A) (ha : u a = u winner) : util (w winner) F ≤ util (w a) (base a) := by
    by_cases haw : a = winner
    · subst a; simp [hbasewinner]
    · rw [hbaseOther a haw a, ite_eq_left ha, hrefprice a ha c hcJ, hrefprice a ha h hhJ]
      nlinarith
  have hbaseRefToOther (a i : A) (ha : u a = u winner) (hi : u i ≠ u winner) :
      util (w a) (base i) ≤ util (w a) (base a) := by
    have hiw : i ≠ winner := by intro he; subst i; exact hi rfl
    rw [hbaseOther i hiw a, ite_eq_right hi, add_zero, hrefprice a ha c hcJ]
    nlinarith [hbaseRef a ha]
  have hbaseOthers (a i : A) (ha : u a ≠ u winner) (hi : u i ≠ u winner) : base a = base i := by
    have haw : a ≠ winner := by intro he; subst a; exact ha rfl
    have hiw : i ≠ winner := by intro he; subst i; exact hi rfl
    simp [base, correction, haw, hiw, ha, hi]
  have hbaseGap (a i : A) (ha : u a ≠ u winner) (hi : u i = u winner) :
      util (w a) (base i) - util (w a) (base a) ≤ b := by
    have haw : a ≠ winner := by intro he; subst a; exact ha rfl
    rw [hbaseOther a haw a, ite_eq_right ha, add_zero]
    by_cases hiw : i = winner
    · subst i
      rw [hbasewinner]
      have hbid := (hwinning a).trans_lt (Nat.lt_floor_add_one (util (w winner) F / w winner c))
      have hval := (div_lt_iff₀ (hcoin a)).mp hbid
      have hmax : w a c ≤ 1 := by rw [hagree a c hcJ]; exact (le_abs_self _).trans (abs_coord_le_one_of_dot_self_eq_one (hu a) c)
      have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
    · rw [hbaseOther i hiw a, ite_eq_left hi]
      have hmax : w a h ≤ 1 := by rw [hagree a h hhJ]; exact (le_abs_self _).trans (abs_coord_le_one_of_dot_self_eq_one (hu a) h)
      have hm := mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
      have heb' : (e : ℝ) ≤ b := by exact_mod_cast heb
      nlinarith
  have hbaseClassPrice (a i : A) (hai : u a = u i) (z : G) (hzJ : z ∈ J) (hzp : 0 < w a z) :
      util (w a) (base i) - util (w a) (base a) ≤ w a z := by
    by_cases ha : u a = u winner
    · have hi : u i = u winner := hai.symm.trans ha
      by_cases hiw : i = winner
      · subst i
        rw [hbasewinner]
        have h1 := hFref a ha
        have h2 := hbaseRef a ha
        linarith
      · by_cases haw : a = winner
        · subst a
          rw [hbaseOther i hiw winner, ite_eq_left hi, hbasewinner]
          have hupz : 0 < u winner z := by rw [← hagree winner z hzJ]; exact hzp
          have hmin := (cheapestPositive_spec hcheap).2 z hupz
          rw [← hagree winner h hhJ, ← hagree winner z hzJ] at hmin
          nlinarith
        · rw [hbaseOther i hiw a, hbaseOther a haw a, ite_eq_left hi, ite_eq_left ha]
          linarith
    · have hi : u i ≠ u winner := by simpa [← hai] using ha
      rw [← hbaseOthers a i ha hi]
      linarith
  have hbaseClass : MixedExchange.ClassEFX w u base := by
    intro a i hai z hz
    by_cases hiw : i = winner
    · subst i
      by_cases ha : a = winner
      · subst a; exact sub_le_self _ (hw winner z)
      · have hau : u a = u winner := hai
        have h1 := hFref a hau
        have h2 := hbaseRef a hau
        rw [hbasewinner]
        linarith [hw a z]
    · have hpos : 0 < w a z := by
        by_cases hzc' : z = c
        · simpa [hzc'] using hcoin a
        · have hic : u i = u winner := by
            by_contra hn
            have hzero : base i z = 0 := by simp [base, hiw, correction, hn, Pi.single_apply, hzc']
            rw [hzero] at hz
            omega
          have hzh : z = h := by
            by_contra hn
            have hzero : base i z = 0 := by simp [base, hiw, correction, hic, Pi.single_apply, hzc', hn]
            rw [hzero] at hz
            omega
          rw [hzh, hrefprice a (hai.trans hic) h hhJ]
          exact hhp
      have hzJ : z ∈ J := by
        by_cases hzc' : z = c
        · simpa [hzc'] using hcJ
        · have hzh : z = h := by
            by_contra hn
            have hzero : base i z = 0 := by
              by_cases hic : u i = u winner <;>
                simp [base, hiw, correction, hic, Pi.single_apply, hzc', hn]
            rw [hzero] at hz
            omega
          simpa [hzh] using hhJ
      have hg := hbaseClassPrice a i hai z hzJ hpos
      linarith
  have hH' : Real.sqrt 2 * (((b : ℝ) + 1) + 1) / σ ≤ H := by
    have he : (b : ℝ) + 1 + 1 = (b : ℝ) + 2 := by ring
    rwa [he]
  obtain ⟨m, hmshare, hmpos, hmEF, hmRef, hmOther, hmbound⟩ :=
    exists_agent_reference_menu u winner ((b : ℝ) + 1) σ H hu hupos (by positivity) hσ hsep hH'
  have hminside (a : A) (z : G) (hz : 0 < m a z) : z ∈ J := by
    by_contra hn
    have hp := hmpos a z hz
    rw [hout a z hn] at hp
    linarith
  have hmutil (a i : A) : util (w a) (m i) = util (u a) (m i) :=
    util_eq_on_positive_support _ _ _ (fun z hz => hagree a z (hminside i z hz))
  let X : A → G → ℕ := fun a => base a + m a
  have hclass : MixedExchange.ClassEFX w u X := by
    apply MixedExchange.classEFX_add_of_new_prices hbaseClass hmshare
    intro a i hai z hz
    have hzJ := hminside a z hz
    have hpos : 0 < w a z := by rw [hagree a z hzJ]; exact hmpos a z hz
    exact hbaseClassPrice a i hai z hzJ hpos
  have hcross (a i : A) (hai : u a ≠ u i) : util (w a) (X i) ≤ util (w a) (X a) := by
    simp only [X, util_add, hmutil]
    by_cases ha : u a = u winner
    · have hi : u i ≠ u winner := by intro he; exact hai (ha.trans he.symm)
      have hb := hbaseRefToOther a i ha hi
      have hm := hmEF a i
      linarith
    · by_cases hi : u i = u winner
      · have hb := hbaseGap a i ha hi
        have hm := hmOther a i ha hi
        linarith
      · rw [← hbaseOthers a i ha hi]
        have hm := hmEF a i
        linarith
  have hfair : EFX w X := by
    intro a i z hz
    by_cases hai : u a = u i
    · exact hclass a i hai z hz
    · exact (sub_le_self _ (hw a z)).trans (hcross a i hai)
  let S : A → G → ℕ := fun a => correction a + m a
  have hX (a : A) : (if a = winner then F else Pi.single c d) + S a = X a := by
    by_cases ha : a = winner <;> simp [X, base, S, correction, ha, add_assoc]
  have hfun : (fun a => (if a = winner then F else Pi.single c d) + S a) = X := funext hX
  have hprices (a i : A) (hai : u a = u i) (z : G) (hzJ : z ∈ J) (hzpos : 0 < w a z) :
      util (w a) (X i) - util (w a) (X a) ≤ w a z := by
    have hb := hbaseClassPrice a i hai z hzJ hzpos
    have hm : m i = m a := (hmshare a i hai).symm
    simp only [X, util_add, hm]
    linarith
  refine ⟨winner, d, S, rfl, hwinning, ?_, ?_, ?_, ?_⟩
  · intro a z
    have hm := hmbound a z
    have hc : correction a z ≤ b := by
      dsimp [correction]
      split_ifs
      · by_cases hz : z = h <;> simp [Pi.single_apply, hz, heb]
      · exact Nat.zero_le _
    change correction a z + m a z ≤ 2 * H + b
    omega
  · intro a z hz
    by_cases hm : 0 < m a z
    · exact ⟨hminside a z hm, hmpos a z hm⟩
    · have hc : 0 < correction a z := by change 0 < correction a z + m a z at hz; omega
      have hac : a ≠ winner ∧ u a = u winner := by
        by_contra hn
        simp [correction, hn] at hc
      have hzh : z = h := by
        by_contra hn
        simp [correction, hac, Pi.single_apply, hn] at hc
      subst z
      exact ⟨hhJ, by simpa [hac.2] using hhpos⟩
  · intro a i hai ha
    have hi : u i ≠ u winner := by simpa [← hai] using ha
    simp [S, correction, ha, hi, hmshare a i hai]
  · simpa only [hfun, hX] using (show EFX w X ∧
        (∀ a i, u a ≠ u i → util (w a) (X i) ≤ util (w a) (X a)) ∧
        ∀ a i, u a = u i → ∀ z ∈ J, 0 < w a z →
          util (w a) (X i) - util (w a) (X a) ≤ w a z from ⟨hfair, hcross, hprices⟩)

end FairInventories
