import FairInventories.MixedBudget

namespace FairInventories

noncomputable section

theorem mixedM_le_polynomial {n p q t : ℕ} {η σ : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (ht : 1 ≤ t) (hpn : p ≤ n)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    (mixedM n p q t η σ : ℝ) ≤
      588 * p * q * t * ((n : ℝ) + (q : ℝ) ^ 2) / (η ^ 3 * σ) := by
  let R : ℝ := 1 / η
  let A : ℝ := mixedA n q η σ
  let Y : ℝ := q * t * A * R
  have hR : 1 ≤ R := (le_div_iff₀ hη).2 (by simpa)
  have hR0 : 0 ≤ R := by positivity
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ⟨hnA, hqA, hbA, hAupper⟩ := mixedA_bounds (n := n) hq hη hη1 hσ hσ1
  have hA1 : 1 ≤ A := by dsimp [A]; exact_mod_cast hq.trans hqA
  have hqA' : (q : ℝ) ≤ A := by dsimp [A]; exact_mod_cast hqA
  have hbA' : (mixedB η : ℝ) ≤ A := by dsimp [A]; exact_mod_cast hbA
  have hpA : (p : ℝ) ≤ A := by dsimp [A]; exact_mod_cast hpn.trans hnA
  have hA0 : 0 ≤ A := by positivity
  have htA : 1 ≤ (t : ℝ) * A := by nlinarith
  have hYt : (t : ℝ) * A ≤ Y := by
    calc
      _ ≤ (q : ℝ) * (t * A) := le_mul_of_one_le_left (by positivity) hq'
      _ ≤ (q : ℝ) * (t * A) * R := le_mul_of_one_le_right (by positivity) hR
      _ = _ := by dsimp [Y]; ring
  have hYA : A ≤ Y := (le_mul_of_one_le_left hA0 ht').trans hYt
  have hY1 : 1 ≤ Y := hA1.trans hYA
  have hYq : (q : ℝ) ≤ Y := by
    calc
      _ ≤ (q : ℝ) * (t * A) := le_mul_of_one_le_right (by positivity) htA
      _ ≤ (q : ℝ) * (t * A) * R := le_mul_of_one_le_right (by positivity) hR
      _ = _ := by dsimp [Y]; ring
  have hUb : mixedU n q t η σ ≤ t * mixedA n q η σ :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hU : (mixedU n q t η σ : ℝ) ≤ t * A := by dsimp [A]; exact_mod_cast hUb
  have hL : (mixedL n q t η σ : ℝ) ≤ t * A * R + 1 := by
    have hc := (Nat.ceil_lt_add_one
      (show 0 ≤ (mixedU n q t η σ : ℝ) / η by positivity)).le
    change (mixedL n q t η σ : ℝ) ≤ (mixedU n q t η σ : ℝ) / η + 1 at hc
    calc
      _ ≤ (mixedU n q t η σ : ℝ) / η + 1 := hc
      _ ≤ (t : ℝ) * A / η + 1 := by gcongr
      _ = _ := by dsimp [R]; ring
  have hfirst :
      (t - 1) * (mixedA n q η σ + q - 1) ≤ t * (mixedA n q η σ + q) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hfirst' :
      ((t - 1 : ℕ) : ℝ) * (mixedA n q η σ + q - 1 : ℕ) ≤ t * (A + q) := by
    dsimp [A]
    exact_mod_cast hfirst
  have hD : (mixedD n q t η σ : ℝ) ≤ 5 * Y := by
    have hD' : (mixedD n q t η σ : ℝ) ≤ t * (A + q) + q * (t * A * R + 1) + A := by
      simp only [mixedD, Nat.cast_add, Nat.cast_mul]
      exact add_le_add (add_le_add hfirst' (mul_le_mul_of_nonneg_left hL (by positivity))) hbA'
    have hf : (t : ℝ) * (A + q) ≤ 2 * Y := by nlinarith
    have hqL : (q : ℝ) * (t * A * R + 1) ≤ 2 * Y := by
      have he : (q : ℝ) * (t * A * R + 1) = Y + q := by dsimp [Y]; ring
      rw [he]
      linarith
    linarith
  have hYR : Y ≤ Y * R := le_mul_of_one_le_right (by positivity) hR
  have hQ : (mixedQ n q t η σ : ℝ) ≤ 6 * Y * R := by
    have hc := (Nat.ceil_lt_add_one
      (show 0 ≤ (mixedD n q t η σ : ℝ) / η by positivity)).le
    change (mixedQ n q t η σ : ℝ) ≤ (mixedD n q t η σ : ℝ) / η + 1 at hc
    have hD' : (mixedD n q t η σ : ℝ) / η ≤ 5 * Y * R := by
      calc
        _ ≤ 5 * Y / η := (div_le_div_iff_of_pos_right hη).2 hD
        _ = _ := by dsimp [R]; ring
    nlinarith
  have hsmall : A ≤ (p : ℝ) * Y * R := by
    calc
      A ≤ Y := hYA
      _ ≤ Y * R := hYR
      _ ≤ (p : ℝ) * (Y * R) := le_mul_of_one_le_left (by positivity) hp'
      _ = _ := by ring
  have htail : (p : ℝ) * (p - 1 : ℕ) ≤ p * Y * R := by
    have hsub : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    calc
      _ ≤ (p : ℝ) * A := by gcongr; exact hsub.trans hpA
      _ ≤ (p : ℝ) * (Y * R) := by gcongr; exact hYA.trans hYR
      _ = _ := by ring
  have hmain : (mixedM n p q t η σ : ℝ) ≤ 14 * p * Y * R := by
    have hsub : ((2 * p - 1 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by
      exact_mod_cast Nat.sub_le (2 * p) 1
    have hpayment : ((2 * p - 1 : ℕ) : ℝ) * mixedQ n q t η σ ≤ 12 * p * Y * R := by
      calc
        _ ≤ 2 * (p : ℝ) * (6 * Y * R) := by gcongr
        _ = _ := by ring
    simp only [mixedM, Nat.cast_add, Nat.cast_mul]
    change A + ((2 * p - 1 : ℕ) : ℝ) * mixedQ n q t η σ +
      (p : ℝ) * (p - 1 : ℕ) ≤ 14 * p * Y * R
    linarith
  calc
    (mixedM n p q t η σ : ℝ) ≤ 14 * p * Y * R := hmain
    _ = 14 * p * q * t * A * R ^ 2 := by dsimp [Y]; ring
    _ ≤ 14 * p * q * t * (42 * ((n : ℝ) + (q : ℝ) ^ 2) / (η * σ)) * R ^ 2 := by
      gcongr
    _ = _ := by dsimp [R]; ring

theorem mixedSingleM_le_polynomial {n t : ℕ} {η σ : ℝ}
    (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    (mixedSingleM n t η σ : ℝ) ≤ 131 * (n : ℝ) ^ 2 * t / (η ^ 2 * σ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hA := mixedSingleA_le hn hη hη1 hσ hσ1
  have hη2 : η ^ 2 ≤ 1 := by nlinarith
  have hd : η ^ 2 * σ ≤ 1 := by nlinarith
  have hdom : (1 : ℝ) ≤ (n : ℝ) ^ 2 * t / (η ^ 2 * σ) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith
  have hU : ((t - 1) * (mixedSingleA n η σ - 1) : ℕ) ≤ t * mixedSingleA n η σ :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hU' : (((t - 1) * (mixedSingleA n η σ - 1) : ℕ) : ℝ) ≤
      t * (mixedSingleA n η σ : ℝ) := by exact_mod_cast hU
  have hc := (Nat.ceil_lt_add_one
    (show 0 ≤ ((((t - 1) * (mixedSingleA n η σ - 1) : ℕ) : ℝ) / η) by positivity)).le
  change (mixedSingleM n t η σ : ℝ) ≤
    (((t - 1) * (mixedSingleA n η σ - 1) : ℕ) : ℝ) / η + 1 at hc
  calc
    (mixedSingleM n t η σ : ℝ) ≤
      (((t - 1) * (mixedSingleA n η σ - 1) : ℕ) : ℝ) / η + 1 := hc
    _ ≤ (t : ℝ) * (130 * (n : ℝ) ^ 2 / (η * σ)) / η + 1 := by
      gcongr
      exact hU'.trans (mul_le_mul_of_nonneg_left hA (by positivity))
    _ = 130 * ((n : ℝ) ^ 2 * t / (η ^ 2 * σ)) + 1 := by ring
    _ ≤ 131 * ((n : ℝ) ^ 2 * t / (η ^ 2 * σ)) := by linarith
    _ = _ := by ring

end

end FairInventories
