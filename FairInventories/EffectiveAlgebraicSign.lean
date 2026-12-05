import FairInventories.EffectiveRationalPolynomial

namespace FairInventories
namespace EffectiveBasis
namespace AlgebraicInput

open scoped Polynomial Topology

def Separated (B : RatBall) : Prop := B.2 < B.1 ∨ B.1 < -B.2

instance separatedDecidable (B : RatBall) : Decidable (Separated B) := inferInstanceAs (Decidable (_ ∨ _))

theorem separated_positive {B : RatBall} {x : ℝ} (hx : Holds B x) (hB : B.2 < B.1) : 0 < x := by
  have hh : ((B.2 : ℚ) : ℝ) < B.1 := by exact_mod_cast hB
  have hlo := (abs_le.mp hx).1
  linarith

theorem separated_negative {B : RatBall} {x : ℝ} (hx : Holds B x) (hB : B.1 < -B.2) : x < 0 := by
  have hh : ((B.1 : ℚ) : ℝ) < -(B.2 : ℝ) := by exact_mod_cast hB
  have hhi := (abs_le.mp hx).2
  linarith

theorem exists_separated_eval (p q : ℚ[X]) (l u : ℚ) (θ : ℝ)
    (hc : RootCertificate p l u θ) (hq : evalReal q θ ≠ 0) :
    ∃ n, Separated (ballEval q (rootBall p l u n)) := by
  obtain ⟨hcenter, hradius⟩ := converges_eval q (converges_rootBall p l u θ hc)
  by_cases hpos : 0 < evalReal q θ
  · have hh := (hcenter.sub hradius).eventually_const_lt (by simpa using hpos)
    have he : ∀ᶠ n : ℕ in Filter.atTop, Separated (ballEval q (rootBall p l u n)) := by
      filter_upwards [hh] with n hn
      left
      exact Rat.cast_lt.mp (show (((ballEval q (rootBall p l u n)).2 : ℚ) : ℝ) <
        (((ballEval q (rootBall p l u n)).1 : ℚ) : ℝ) by linarith)
    exact he.exists
  · have hneg : evalReal q θ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hq
    have hh := (hcenter.add hradius).eventually_lt_const (by simpa using hneg)
    have he : ∀ᶠ n : ℕ in Filter.atTop, Separated (ballEval q (rootBall p l u n)) := by
      filter_upwards [hh] with n hn
      right
      exact Rat.cast_lt.mp (show (((ballEval q (rootBall p l u n)).1 : ℚ) : ℝ) <
        ((-(ballEval q (rootBall p l u n)).2 : ℚ) : ℝ) by push_cast; linarith)
    exact he.exists

theorem eval_zero_iff_remainder (p : ℚ[X]) (hp : p.Monic) (hi : Irreducible p)
    (θ : ℝ) (hθ : evalReal p θ = 0) (q : ℚ[X]) : evalReal q θ = 0 ↔ q %ₘ p = 0 := by
  have hθ' : Polynomial.aeval θ p = 0 := hθ
  have hmin : p = minpoly ℚ θ := minpoly.eq_of_irreducible_of_monic hi hθ' hp
  rw [Polynomial.modByMonic_eq_zero_iff_dvd hp, hmin]
  exact minpoly.dvd_iff.symm

/-- Exact sign decision from a monic irreducible polynomial and a certified rational isolating interval. -/
def decidePolynomialNonpositive (p : ℚ[X]) (hp : p.Monic) (hi : Irreducible p)
    (l u : ℚ) (θ : ℝ) (hc : RootCertificate p l u θ) (q : ℚ[X]) : Decidable (evalReal q θ ≤ 0) :=
  if hz : polyIsZero (rationalRemainder q p hp) then
    have hz' : q %ₘ p = 0 := by rw [← rationalRemainder_eq q p hp]; exact (polyIsZero_iff _).mp hz
    isTrue (le_of_eq ((eval_zero_iff_remainder p hp hi θ hc.root q).mpr hz'))
  else
    let hn := exists_separated_eval p q l u θ hc (fun h => hz ((polyIsZero_iff _).mpr (by
      rw [rationalRemainder_eq]
      exact (eval_zero_iff_remainder p hp hi θ hc.root q).mp h)))
    let n := Nat.find hn
    let B := ballEval q (rootBall p l u n)
    have hs : Separated B := Nat.find_spec hn
    have hval : Holds B (evalReal q θ) := holds_eval q (holds_rootBall p l u θ hc n)
    if hpos : B.2 < B.1 then
      isFalse (not_le_of_gt (separated_positive hval hpos))
    else
      isTrue (separated_negative hval (hs.resolve_left hpos)).le

/-- Compare any two elements of the common number field represented by rational polynomials. -/
def decidePolynomialLe (p : ℚ[X]) (hp : p.Monic) (hi : Irreducible p)
    (l u : ℚ) (θ : ℝ) (hc : RootCertificate p l u θ) (q r : ℚ[X]) :
    Decidable (evalReal q θ ≤ evalReal r θ) := by
  letI := decidePolynomialNonpositive p hp hi l u θ hc (polySub q r)
  apply decidable_of_iff (evalReal (polySub q r) θ ≤ 0)
  simp only [polySub_eq, evalReal, Polynomial.eval₂_sub]
  exact sub_nonpos


/-- A sign computation whose real root appears only in its correctness proposition. -/
def computePolynomialNonpositive (p : ℚ[X]) (hp : p.Monic) (hi : Irreducible p) (l u : ℚ)
    (hex : ∃ θ : ℝ, RootCertificate p l u θ) (q : ℚ[X]) :
    {b : Bool // ∀ θ : ℝ, RootCertificate p l u θ → (b = true ↔ evalReal q θ ≤ 0)} :=
  if hz : polyIsZero (rationalRemainder q p hp) then
    ⟨true, fun θ hc => by
      have hq0 : evalReal q θ = 0 := (eval_zero_iff_remainder p hp hi θ hc.root q).mpr (by
        rw [← rationalRemainder_eq q p hp]; exact (polyIsZero_iff _).mp hz)
      simp [hq0]⟩
  else
    have hn : ∃ n, Separated (ballEval q (rootBall p l u n)) := by
      obtain ⟨θ, hc⟩ := hex
      exact exists_separated_eval p q l u θ hc (fun h => hz ((polyIsZero_iff _).mpr (by
        rw [rationalRemainder_eq q p hp]; exact (eval_zero_iff_remainder p hp hi θ hc.root q).mp h)))
    let n := Nat.find hn
    let B := ballEval q (rootBall p l u n)
    have hs : Separated B := Nat.find_spec hn
    if hpos : B.2 < B.1 then
      ⟨false, fun θ hc => by
        have hh : 0 < evalReal q θ := separated_positive (holds_eval q (holds_rootBall p l u θ hc n)) hpos
        simp only [Bool.false_eq_true, false_iff]
        exact not_le_of_gt hh⟩
    else
      ⟨true, fun θ hc => by
        have hh : evalReal q θ < 0 := separated_negative (holds_eval q (holds_rootBall p l u θ hc n)) (hs.resolve_left hpos)
        simp [hh.le]⟩

end AlgebraicInput
end EffectiveBasis
end FairInventories
