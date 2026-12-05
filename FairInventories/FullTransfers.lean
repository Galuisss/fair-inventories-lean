import FairInventories.FullBudget

namespace FairInventories

namespace FullSupport

theorem finite_shift_average {S D : Type*} [Fintype S] [Nonempty S] [Fintype D]
    (weight : S → ℝ) (gap : D → ℝ) (cut : S → D → Prop)
    [∀ s d, Decidable (cut s d)]
    {width : ℝ} (hwidth : 0 < width) (hweight : ∀ s, 0 ≤ weight s)
    (hsum : ∑ s, weight s = width) (hgap : ∀ d, 0 < gap d)
    (hcover : ∀ d, (∑ s, if cut s d then weight s else 0) ≤ gap d) :
    ∃ s, (∑ d, if cut s d then 1 / gap d else 0) ≤ Fintype.card D / width := by
  classical
  let cost (s : S) : ℝ := ∑ d, if cut s d then 1 / gap d else 0
  have hweighted : (∑ s, weight s * cost s) ≤ Fintype.card D := by
    dsimp [cost]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _d : D, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro d _
        have heq : (∑ s, weight s * (if cut s d then 1 / gap d else 0)) =
            (∑ s, if cut s d then weight s else 0) / gap d := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro s _
          split_ifs <;> simp [div_eq_mul_inv]
        rw [heq]
        exact (div_le_one (hgap d)).mpr (hcover d)
      _ = Fintype.card D := by simp
  obtain ⟨s₀, hs₀⟩ := Finite.exists_min cost
  have hmin : width * cost s₀ ≤ ∑ s, weight s * cost s := by
    calc
      width * cost s₀ = ∑ s, weight s * cost s₀ := by rw [← Finset.sum_mul, hsum]
      _ ≤ _ := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (hs₀ s) (hweight s)
  refine ⟨s₀, ?_⟩
  apply (le_div_iff₀ hwidth).2
  simpa [cost, mul_comm] using hmin.trans hweighted

noncomputable def cutCopies (t : ℕ) (m g : ℝ) : ℕ :=
  ⌈4 * (separation t m + 2 * delta t m * slope t m + 2) / g + 8 * slope t m⌉₊

noncomputable def cutCharge (q : ℕ) (l u : ℝ) : ℕ := ⌈(q : ℝ) * (l + u) / 2⌉₊

theorem slope_pos {t : ℕ} {m : ℝ} (hm : 0 < m) : 0 < slope t m := by
  unfold slope residualBound
  positivity

theorem chargeError_pos {t : ℕ} {m : ℝ} (ht : 1 ≤ t) (hm : 0 < m) :
    0 < chargeError t m := by
  unfold chargeError
  have hd := delta_pos ht hm
  have hG : 0 ≤ residualBound t := by unfold residualBound; positivity
  positivity

theorem separation_pos {t : ℕ} {m : ℝ} (ht : 1 ≤ t) (hm : 0 < m) :
    0 < separation t m := by
  have hd := delta_pos ht hm
  have hD := chargeError_pos ht hm
  have hG : 0 ≤ residualBound t := by unfold residualBound; positivity
  unfold separation
  positivity

theorem cut_numerator_le {t : ℕ} {m : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) :
    separation t m + 2 * delta t m * slope t m + 2 ≤ 24 := by
  have hA := separation_le ht hm hm1
  have hL := slope_le ht hm hm1
  have hd := delta_pos ht hm
  have hdt := scaled_delta (m := m) ht
  have hm0 := ne_of_gt hm
  have hscale : delta t m * (38 * (t : ℝ) / m) = 38 / 128 := by
    field_simp
    nlinarith [hdt]
  have hprod := mul_le_mul_of_nonneg_left hL hd.le
  rw [hscale] at hprod
  linarith

theorem cutCopies_le {t : ℕ} {m g : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) (hg : 0 < g) :
    (cutCopies t m g : ℝ) ≤ 96 / g + 305 * t / m := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hA := separation_pos ht hm
  have hL := slope_pos (t := t) hm
  have hd := delta_pos ht hm
  have hnum := cut_numerator_le ht hm hm1
  have hLb := slope_le ht hm hm1
  have hc := Nat.ceil_lt_add_one (show
      0 ≤ 4 * (separation t m + 2 * delta t m * slope t m + 2) / g + 8 * slope t m
      by positivity)
  have hfirst : 4 * (separation t m + 2 * delta t m * slope t m + 2) / g ≤ 96 / g := by
    gcongr
    linarith
  have htm : (1 : ℝ) ≤ t / m := by
    apply (le_div_iff₀ hm).2
    simpa using hm1.trans ht'
  change (⌈4 * (separation t m + 2 * delta t m * slope t m + 2) / g +
    8 * slope t m⌉₊ : ℝ) ≤ _
  ring_nf at hc hLb htm hfirst ⊢
  linarith

theorem sum_cutCopies_le {D : Type*} [Fintype D]
    {n t : ℕ} {m : ℝ} (gap : D → ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1)
    (hgap : ∀ d, 0 < gap d) (hcard : Fintype.card D ≤ n)
    (hinv : (∑ d, 1 / gap d) ≤ 128 * n * t / m) :
    (∑ d, (cutCopies t m (gap d) : ℝ)) ≤ 12593 * n * t / m := by
  have hcard' : (Fintype.card D : ℝ) ≤ n := by exact_mod_cast hcard
  calc
    _ ≤ ∑ d, (96 / gap d + 305 * (t : ℝ) / m) := by
      exact Finset.sum_le_sum fun d _ => cutCopies_le ht hm hm1 (hgap d)
    _ = 96 * (∑ d, 1 / gap d) + Fintype.card D * (305 * (t : ℝ) / m) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv]
    _ ≤ 96 * (128 * (n : ℝ) * t / m) + n * (305 * (t : ℝ) / m) := by gcongr
    _ = 12593 * n * t / m := by ring

theorem filtered_cutCopies_le {D : Type*} [Fintype D]
    {t : ℕ} {m B : ℝ} (gap : D → ℝ) (cut : D → Prop) [DecidablePred cut]
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) (hgap : ∀ d, 0 < gap d)
    (hinv : (∑ d, if cut d then 1 / gap d else 0) ≤ B) :
    (∑ d, if cut d then (cutCopies t m (gap d) : ℝ) else 0) ≤
      96 * B + 305 * t / m * Fintype.card D := by
  calc
    _ ≤ ∑ d, (96 * (if cut d then 1 / gap d else 0) + 305 * (t : ℝ) / m) := by
      apply Finset.sum_le_sum
      intro d _
      by_cases hd : cut d
      · simpa only [hd, reduceIte, mul_one_div] using cutCopies_le ht hm hm1 (hgap d)
      · simp only [hd, reduceIte, mul_zero, zero_add]
        positivity
    _ = 96 * (∑ d, if cut d then 1 / gap d else 0) +
        305 * t / m * Fintype.card D := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
    _ ≤ _ := by gcongr

theorem cut_high_advantage {q : ℕ} {l u a : ℝ}
    (hl : 0 ≤ l) (hu : l ≤ u) :
    (q : ℝ) * (a - (l + u) / 2) - 1 < (q : ℝ) * a - cutCharge q l u := by
  have hu0 := hl.trans hu
  have hc := Nat.ceil_lt_add_one (show 0 ≤ (q : ℝ) * (l + u) / 2 by positivity)
  unfold cutCharge
  nlinarith

theorem cut_low_advantage {q : ℕ} {l u a : ℝ} :
    (q : ℝ) * ((l + u) / 2 - a) ≤ (cutCharge q l u : ℝ) - (q : ℝ) * a := by
  have hc := Nat.le_ceil ((q : ℝ) * (l + u) / 2)
  unfold cutCharge
  nlinarith

theorem cutCopies_lower (t : ℕ) (m g : ℝ) :
    4 * (separation t m + 2 * delta t m * slope t m + 2) / g + 8 * slope t m ≤
      (cutCopies t m g : ℝ) := Nat.le_ceil _

theorem small_gap_margin {t : ℕ} {m g e : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hg : 0 < g) (he : e < 2 * delta t m) :
    separation t m + slope t m * e < (cutCopies t m g : ℝ) * g / 2 - 1 := by
  have hA := separation_pos ht hm
  have hL := slope_pos (t := t) hm
  have hd := delta_pos ht hm
  have hq := cutCopies_lower t m g
  have hqg := mul_le_mul_of_nonneg_right hq (show 0 ≤ g / 2 by positivity)
  have heq :
      (4 * (separation t m + 2 * delta t m * slope t m + 2) / g + 8 * slope t m) *
        (g / 2) = 2 * (separation t m + 2 * delta t m * slope t m + 2) +
          4 * slope t m * g := by field_simp; ring
  rw [heq] at hqg
  nlinarith

theorem large_gap_margin {t : ℕ} {m g e ρ : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hg : 0 < g)
    (hρg : g / 2 ≤ ρ) (hρe : e / 4 ≤ ρ) :
    separation t m + slope t m * e < (cutCopies t m g : ℝ) * ρ - 1 := by
  have hA := separation_pos ht hm
  have hL := slope_pos (t := t) hm
  have hd := delta_pos ht hm
  let C := separation t m + 2 * delta t m * slope t m + 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hq := cutCopies_lower t m g
  have hρ : 0 ≤ ρ := by linarith
  have hqρ := mul_le_mul_of_nonneg_right hq hρ
  have hfirst := mul_le_mul_of_nonneg_left hρg (show 0 ≤ 4 * C / g by positivity)
  have heq : (4 * C / g) * (g / 2) = 2 * C := by field_simp; ring
  rw [heq] at hfirst
  dsimp [C] at hfirst
  nlinarith [mul_le_mul_of_nonneg_left hρe hL.le]

theorem zero_cut_positive_advantage {n J : ℕ} {u bid : ℝ}
    (hu : 0 < u) (hbid : u ≤ bid) :
    (n : ℝ) * bid + J ≤
      ((n + ⌈2 * (J : ℝ) / u⌉₊ : ℕ) : ℝ) * bid - J := by
  have hceil := Nat.le_ceil (2 * (J : ℝ) / u)
  have hmul := (div_le_iff₀ hu).mp hceil
  have hprice := mul_le_mul_of_nonneg_left hbid
    (show (0 : ℝ) ≤ ⌈2 * (J : ℝ) / u⌉₊ by positivity)
  push_cast
  nlinarith

end FullSupport

end FairInventories
