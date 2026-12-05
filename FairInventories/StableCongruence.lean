import FairInventories.StableMenu

namespace FairInventories
namespace StableEF

open scoped BigOperators

variable {G I : Type*} [Fintype G] [Fintype I]

theorem intUtil_mul (w : G → ℝ) (u : G → ℤ) (c : ℤ) :
    intUtil w (fun z => c * u z) = (c : ℝ) * intUtil w u := by
  simp only [intUtil, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem correct_one_congruence (w : I → G → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : AngleSeparated w δ) (a : I → ℕ) (s : ℕ) (hs : Nat.Prime s)
    (hW : s ∣ ∑ i, a i) (j : I) (haj : ¬ s ∣ a j) (K : G → ℤ) :
    ∃ b : I → G → ℤ, SignedEF w b ∧
      (∀ z, (s : ℤ) ∣ K z - ∑ i, (a i : ℤ) * b i z) ∧
      ∀ i z, |(b i z : ℝ)| ≤ s * (1 + 1 / Real.sin (min δ (Real.pi / 2))) := by
  classical
  obtain ⟨c, d, hcd⟩ := (hs.coprime_iff_not_dvd.mpr haj).symm.isCoprime
  let ζ : G → ℤ := fun z => -c * K z
  obtain ⟨b, hb0, hbmod, hbEF, hbB⟩ := exists_anchor_menu w δ hδ hsep j s hs.pos ζ
  refine ⟨b, hbEF, ?_, hbB⟩
  intro z
  have hsum : (s : ℤ) ∣ (∑ i, (a i : ℤ) * (b i z - ζ z)) + (a j : ℤ) * ζ z := by
    have hterm : ∀ i : I, (s : ℤ) ∣
        (a i : ℤ) * (b i z - ζ z) + if i = j then (a i : ℤ) * ζ z else 0 := by
      intro i
      by_cases hi : i = j
      · subst i
        simp [hb0]
      · simp only [hi, if_false, add_zero]
        exact dvd_mul_of_dvd_right (hbmod i hi z) _
    convert Finset.dvd_sum (s := Finset.univ) (fun i _ => hterm i) using 1
    simp [Finset.sum_add_distrib]
  have hsum' : (s : ℤ) ∣ (∑ i, (a i : ℤ) * b i z) -
      (∑ i, (a i : ℤ)) * ζ z + (a j : ℤ) * ζ z := by
    simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] using hsum
  have hW' : (s : ℤ) ∣ (∑ i, (a i : ℤ)) * ζ z := by
    exact dvd_mul_of_dvd_left (by exact_mod_cast hW) _
  have hK : (s : ℤ) ∣ K z + (a j : ℤ) * ζ z := by
    refine ⟨d * K z, ?_⟩
    dsimp [ζ]
    linear_combination -K z * hcd
  convert dvd_sub (dvd_sub hK hsum') hW' using 1 <;> ring

/-- Successive congruence correction, with an explicit geometric-series budget. -/
theorem exists_congruence_increments (w : I → G → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hsep : AngleSeparated w δ) (a : I → ℕ) (hgcd : Finset.univ.gcd a = 1)
    (R : ℕ) (hR : 0 < R) (hRW : R ∣ ∑ i, a i) (K : G → ℤ) :
    ∃ h : I → G → ℤ, SignedEF w h ∧
      (∀ z, (R : ℤ) ∣ K z - ∑ i, (a i : ℤ) * h i z) ∧
      ∀ i z, |(h i z : ℝ)| ≤
        2 * ((R : ℝ) - 1) * (1 + 1 / Real.sin (min δ (Real.pi / 2))) := by
  classical
  let C := 1 + 1 / Real.sin (min δ (Real.pi / 2))
  have hsin : 0 < Real.sin (min δ (Real.pi / 2)) := Real.sin_pos_of_pos_of_lt_pi
    (lt_min hδ Real.pi_div_two_pos)
    ((min_le_right δ (Real.pi / 2)).trans_lt (by linarith [Real.pi_pos]))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  induction R using Nat.strong_induction_on generalizing K with
  | h R ih =>
    by_cases hR1 : R = 1
    · subst R
      refine ⟨0, fun _ _ => le_rfl, ?_, ?_⟩
      · intro z; simp
      · intro i z; simp
    obtain ⟨s, hs, hsR⟩ := Nat.exists_prime_and_dvd hR1
    have hj : ∃ j, ¬ s ∣ a j := by
      by_contra hn
      push_neg at hn
      have hd := Finset.dvd_gcd (s := Finset.univ) (fun i _ => hn i)
      rw [hgcd] at hd
      exact hs.not_dvd_one hd
    obtain ⟨j, haj⟩ := hj
    obtain ⟨b, hbEF, hbmod, hbB⟩ := correct_one_congruence w δ hδ hsep a s hs
      (hsR.trans hRW) j haj K
    let K' : G → ℤ := fun z => (K z - ∑ i, (a i : ℤ) * b i z) / s
    have hK : ∀ z, K z - ∑ i, (a i : ℤ) * b i z = (s : ℤ) * K' z := by
      intro z
      dsimp [K']
      exact (Int.mul_ediv_cancel' (hbmod z)).symm
    have hR' : 0 < R / s := Nat.div_pos (Nat.le_of_dvd hR hsR) hs.pos
    have hsmall : R / s < R := Nat.div_lt_self hR hs.one_lt
    have hdiv : R / s ∣ ∑ i, a i := (Nat.div_dvd_of_dvd hsR).trans hRW
    obtain ⟨h, hhEF, hhmod, hhB⟩ := ih (R / s) hsmall hR' hdiv K'
    let H : I → G → ℤ := fun i z => b i z + (s : ℤ) * h i z
    refine ⟨H, ?_, ?_, ?_⟩
    · intro i j
      change intUtil (w i) (b j + fun z => (s : ℤ) * h j z) ≤
        intUtil (w i) (b i + fun z => (s : ℤ) * h i z)
      simp only [intUtil_add, intUtil_mul, Int.cast_natCast]
      exact add_le_add (hbEF i j) (mul_le_mul_of_nonneg_left (hhEF i j) (Nat.cast_nonneg _))
    · intro z
      obtain ⟨q, hq⟩ := hhmod z
      refine ⟨q, ?_⟩
      have hsr : (s : ℤ) * ((R / s : ℕ) : ℤ) = R := by exact_mod_cast Nat.mul_div_cancel' hsR
      dsimp [H]
      simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
      have hsumh : (∑ i, (a i : ℤ) * (s : ℤ) * h i z) = (s : ℤ) * ∑ i, (a i : ℤ) * h i z := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsumh]
      calc
        K z - ((∑ i, (a i : ℤ) * b i z) + (s : ℤ) * ∑ i, (a i : ℤ) * h i z) =
          (s : ℤ) * (K' z - ∑ i, (a i : ℤ) * h i z) := by rw [mul_sub, ← hK z]; ring
        _ = (R : ℤ) * q := by rw [hq, ← mul_assoc, hsr]
    · intro i z
      have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs.two_le
      have hsr : (s : ℝ) * ((R / s : ℕ) : ℝ) = R := by exact_mod_cast Nat.mul_div_cancel' hsR
      calc
        |(H i z : ℝ)| = |(b i z : ℝ) + (s : ℝ) * (h i z : ℝ)| := by simp [H]
        _ ≤ |(b i z : ℝ)| + |(s : ℝ) * (h i z : ℝ)| := abs_add_le _ _
        _ = |(b i z : ℝ)| + (s : ℝ) * |(h i z : ℝ)| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s)]
        _ ≤ (s : ℝ) * C + (s : ℝ) * (2 * ((R / s : ℕ) - (1 : ℝ)) * C) :=
          add_le_add (hbB i z) (mul_le_mul_of_nonneg_left (hhB i z) (Nat.cast_nonneg _))
        _ ≤ 2 * ((R : ℝ) - 1) * C := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hs2) hC]

end StableEF
end FairInventories
