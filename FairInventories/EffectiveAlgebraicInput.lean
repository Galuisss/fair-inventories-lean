import FairInventories.Basic

namespace FairInventories
namespace EffectiveBasis
namespace AlgebraicInput

open scoped Polynomial

abbrev RatInterval := ℚ × ℚ

noncomputable def evalReal (p : ℚ[X]) (x : ℝ) : ℝ := p.eval₂ (Rat.castHom ℝ) x

@[simp] theorem evalReal_rat (p : ℚ[X]) (x : ℚ) : evalReal p x = ((p.eval x : ℚ) : ℝ) := by
  exact Polynomial.eval₂_at_apply (Rat.castHom ℝ) x

/-- Certified input for one real root in a rational isolating interval. -/
structure RootCertificate (p : ℚ[X]) (l u : ℚ) (θ : ℝ) : Prop where
  ordered : l ≤ u
  bracket : p.eval l * p.eval u ≤ 0
  root : evalReal p θ = 0
  contains : (l : ℝ) ≤ θ ∧ θ ≤ u
  unique : ∀ x : ℝ, (l : ℝ) ≤ x → x ≤ u → evalReal p x = 0 → x = θ

/-- Rational bisection; a discovered rational root is retained as a singleton interval. -/
def bisect (p : ℚ[X]) (I : RatInterval) : RatInterval :=
  let m := (I.1 + I.2) / 2
  if p.eval m = 0 then (m, m)
  else if p.eval I.1 * p.eval m ≤ 0 then (I.1, m) else (m, I.2)

def rootInterval (p : ℚ[X]) (l u : ℚ) : ℕ → RatInterval
  | 0 => (l, u)
  | n + 1 => bisect p (rootInterval p l u n)

theorem exists_root_between (p : ℚ[X]) {l u : ℚ} (hlu : l ≤ u)
    (hprod : p.eval l * p.eval u ≤ 0) :
    ∃ x : ℝ, (l : ℝ) ≤ x ∧ x ≤ u ∧ evalReal p x = 0 := by
  have hc : Continuous (evalReal p) := p.continuous_aeval
  have horder : (l : ℝ) ≤ u := by exact_mod_cast hlu
  by_cases hl : p.eval l ≤ 0
  · by_cases hu : 0 ≤ p.eval u
    · obtain ⟨x, hx, he⟩ := intermediate_value_Icc horder hc.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (evalReal p l) (evalReal p u) by
          simpa only [Set.mem_Icc, evalReal_rat, Rat.cast_nonpos, Rat.cast_nonneg] using And.intro hl hu)
      exact ⟨x, hx.1, hx.2, he⟩
    · have hl0 : p.eval l = 0 := by
        have hu' : p.eval u < 0 := lt_of_not_ge hu
        by_contra hn
        have hl' : p.eval l < 0 := lt_of_le_of_ne hl hn
        have hh : (0 : ℚ) < p.eval l * p.eval u := mul_pos_of_neg_of_neg hl' hu'
        linarith
      exact ⟨l, le_rfl, horder, by simp [hl0]⟩
  · have hl' : 0 < p.eval l := lt_of_not_ge hl
    have hu : p.eval u ≤ 0 := by
      by_contra hn
      have hh : (0 : ℚ) < p.eval l * p.eval u := mul_pos hl' (lt_of_not_ge hn)
      linarith
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' horder hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (evalReal p u) (evalReal p l) by
        simpa only [Set.mem_Icc, evalReal_rat, Rat.cast_nonpos, Rat.cast_nonneg] using And.intro hu hl'.le)
    exact ⟨x, hx.1, hx.2, he⟩

theorem bisect_spec (p : ℚ[X]) (I : RatInterval) (hI : I.1 ≤ I.2) :
    I.1 ≤ (bisect p I).1 ∧ (bisect p I).1 ≤ (bisect p I).2 ∧
      (bisect p I).2 ≤ I.2 ∧
      (bisect p I).2 - (bisect p I).1 ≤ (I.2 - I.1) / 2 := by
  dsimp only [bisect]
  split_ifs <;> dsimp <;> constructor <;> try linarith
  all_goals constructor <;> try linarith
  all_goals constructor <;> linarith

theorem bisect_bracket (p : ℚ[X]) (I : RatInterval) (hprod : p.eval I.1 * p.eval I.2 ≤ 0) :
    p.eval (bisect p I).1 * p.eval (bisect p I).2 ≤ 0 := by
  dsimp only [bisect]
  split_ifs with hm hleft
  · simp [hm]
  · exact hleft
  · have hp : 0 < p.eval I.1 * p.eval ((I.1 + I.2) / 2) := lt_of_not_ge hleft
    obtain ⟨hl, hmid⟩ | ⟨hl, hmid⟩ := mul_pos_iff.mp hp
    · have hu : p.eval I.2 ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hmid.le hu
    · have hu : 0 ≤ p.eval I.2 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg hmid.le hu

theorem rootInterval_spec (p : ℚ[X]) (l u : ℚ) (θ : ℝ) (hc : RootCertificate p l u θ) (n : ℕ) :
    let I := rootInterval p l u n
    l ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ u ∧ p.eval I.1 * p.eval I.2 ≤ 0 ∧
      (I.1 : ℝ) ≤ θ ∧ θ ≤ I.2 := by
  induction n with
  | zero => exact ⟨le_rfl, hc.ordered, le_rfl, hc.bracket, hc.contains⟩
  | succ n ih =>
    obtain ⟨hL, hI, hU, hprod, hθL, hθU⟩ := ih
    let I := rootInterval p l u n
    have hb := bisect_spec p I hI
    have hnew : (bisect p I).1 ≤ (bisect p I).2 := hb.2.1
    have hsubL : l ≤ (bisect p I).1 := hL.trans hb.1
    have hsubU : (bisect p I).2 ≤ u := hb.2.2.1.trans hU
    have hbracket := bisect_bracket p I hprod
    obtain ⟨x, hxL, hxU, hx0⟩ := exists_root_between p hnew hbracket
    have hsL : (l : ℝ) ≤ ((bisect p I).1 : ℚ) := by exact_mod_cast hsubL
    have hsU : (((bisect p I).2 : ℚ) : ℝ) ≤ u := by exact_mod_cast hsubU
    have hxθ : x = θ := hc.unique x (hsL.trans hxL) (hxU.trans hsU) hx0
    exact ⟨hsubL, hnew, hsubU, hbracket, hxθ ▸ hxL, hxθ ▸ hxU⟩


theorem rootInterval_width (p : ℚ[X]) (l u : ℚ) (hlu : l ≤ u) (n : ℕ) :
    (rootInterval p l u n).2 - (rootInterval p l u n).1 ≤ (u - l) * (1 / 2 : ℚ) ^ n := by
  induction n with
  | zero => simp [rootInterval]
  | succ n ih =>
    have horder : ∀ m, (rootInterval p l u m).1 ≤ (rootInterval p l u m).2 := by
      intro m
      induction m with
      | zero => exact hlu
      | succ m ihm => exact (bisect_spec p _ ihm).2.1
    have hw := (bisect_spec p (rootInterval p l u n) (horder n)).2.2.2
    change (bisect p (rootInterval p l u n)).2 - (bisect p (rootInterval p l u n)).1 ≤ _
    rw [pow_succ]
    nlinarith

theorem rootInterval_tendsto (p : ℚ[X]) (l u : ℚ) (θ : ℝ) (hc : RootCertificate p l u θ) :
    Filter.Tendsto (fun n => ((rootInterval p l u n).1 : ℝ)) Filter.atTop (nhds θ) ∧
      Filter.Tendsto (fun n => ((rootInterval p l u n).2 : ℝ)) Filter.atTop (nhds θ) := by
  have hpow : Filter.Tendsto (fun n : ℕ => ((u : ℝ) - l) * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((u : ℝ) - l)
  have hw : ∀ n, ((rootInterval p l u n).2 : ℝ) - (rootInterval p l u n).1 ≤
      ((u : ℝ) - l) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hq : (((rootInterval p l u n).2 - (rootInterval p l u n).1 : ℚ) : ℝ) ≤
        (((u - l) * (1 / 2 : ℚ) ^ n : ℚ) : ℝ) := Rat.cast_le.mpr (rootInterval_width p l u hc.ordered n)
    push_cast at hq
    exact hq
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hpow
    intro n
    obtain ⟨_, _, _, _, hlo, hhi⟩ := rootInterval_spec p l u θ hc n
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hlo)]
    linarith [hw n]
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hpow
    intro n
    obtain ⟨_, _, _, _, hlo, hhi⟩ := rootInterval_spec p l u θ hc n
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hhi)]
    linarith [hw n]

end AlgebraicInput
end EffectiveBasis
end FairInventories
