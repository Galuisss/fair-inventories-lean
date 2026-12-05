import FairInventories.EffectiveAlgebraicInput

namespace FairInventories
namespace EffectiveBasis
namespace AlgebraicInput

open scoped BigOperators Polynomial Topology

abbrev RatBall := ℚ × ℚ

noncomputable def Holds (B : RatBall) (x : ℝ) : Prop := |x - (B.1 : ℝ)| ≤ (B.2 : ℝ)

def ballMul (B C : RatBall) : RatBall :=
  (B.1 * C.1, |B.1| * C.2 + |C.1| * B.2 + B.2 * C.2)

def ballPow (B : RatBall) : ℕ → RatBall
  | 0 => (1, 0)
  | n + 1 => ballMul (ballPow B n) B

def ballEval (p : ℚ[X]) (B : RatBall) : RatBall :=
  ∑ i ∈ Finset.range (p.natDegree + 1), ballMul (p.coeff i, 0) (ballPow B i)

def rootBall (p : ℚ[X]) (l u : ℚ) (n : ℕ) : RatBall :=
  let I := rootInterval p l u n
  ((I.1 + I.2) / 2, (I.2 - I.1) / 2)

theorem holds_exact (x : ℚ) : Holds (x, 0) x := by simp [Holds]

theorem holds_zero : Holds (0 : RatBall) (0 : ℝ) := by simp [Holds]

theorem holds_add {B C : RatBall} {x y : ℝ} (hx : Holds B x) (hy : Holds C y) : Holds (B + C) (x + y) := by
  change |x - (B.1 : ℝ)| ≤ (B.2 : ℝ) at hx
  change |y - (C.1 : ℝ)| ≤ (C.2 : ℝ) at hy
  change |x + y - ((B.1 + C.1 : ℚ) : ℝ)| ≤ ((B.2 + C.2 : ℚ) : ℝ)
  push_cast
  calc
    |x + y - ((B.1 : ℝ) + C.1)| = |(x - (B.1 : ℝ)) + (y - C.1)| := by congr 1; ring
    _ ≤ |x - (B.1 : ℝ)| + |y - C.1| := abs_add_le _ _
    _ ≤ (B.2 : ℝ) + C.2 := add_le_add hx hy

theorem holds_mul {B C : RatBall} {x y : ℝ} (hx : Holds B x) (hy : Holds C y) :
    Holds (ballMul B C) (x * y) := by
  have hB : (0 : ℝ) ≤ B.2 := (abs_nonneg _).trans hx
  have hC : (0 : ℝ) ≤ C.2 := (abs_nonneg _).trans hy
  change |x - (B.1 : ℝ)| ≤ (B.2 : ℝ) at hx
  change |y - (C.1 : ℝ)| ≤ (C.2 : ℝ) at hy
  change |x * y - ((B.1 * C.1 : ℚ) : ℝ)| ≤ ((|B.1| * C.2 + |C.1| * B.2 + B.2 * C.2 : ℚ) : ℝ)
  push_cast
  calc
    |x * y - (B.1 : ℝ) * C.1| =
        |(B.1 : ℝ) * (y - C.1) + (C.1 : ℝ) * (x - B.1) + (x - B.1) * (y - C.1)| := by congr 1; ring
    _ ≤ |(B.1 : ℝ) * (y - C.1)| + |(C.1 : ℝ) * (x - B.1)| + |(x - B.1) * (y - C.1)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |(B.1 : ℝ)| * C.2 + |(C.1 : ℝ)| * B.2 + (B.2 : ℝ) * C.2 := by
      simp only [abs_mul]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
        (mul_le_mul hx hy (abs_nonneg _) hB)

theorem holds_pow {B : RatBall} {x : ℝ} (hx : Holds B x) (n : ℕ) : Holds (ballPow B n) (x ^ n) := by
  induction n with
  | zero => simpa [ballPow] using holds_exact 1
  | succ n ih => simpa [ballPow, pow_succ] using holds_mul ih hx

theorem holds_eval (p : ℚ[X]) {B : RatBall} {x : ℝ} (hx : Holds B x) :
    Holds (ballEval p B) (evalReal p x) := by
  unfold ballEval evalReal
  rw [Polynomial.eval₂_eq_sum_range]
  generalize Finset.range (p.natDegree + 1) = S
  induction S using Finset.induction_on with
  | empty => simpa using holds_zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact holds_add (holds_mul (holds_exact (p.coeff i)) (holds_pow hx i)) ih

theorem holds_rootBall (p : ℚ[X]) (l u : ℚ) (θ : ℝ) (hc : RootCertificate p l u θ) (n : ℕ) :
    Holds (rootBall p l u n) θ := by
  obtain ⟨_, _, _, _, hlo, hhi⟩ := rootInterval_spec p l u θ hc n
  dsimp [Holds, rootBall]
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- The concrete convergence statement uses rational casts into the reals. -/
def BallConverges (B : ℕ → RatBall) (x : ℝ) : Prop :=
  Filter.Tendsto (fun n => ((B n).1 : ℝ)) Filter.atTop (nhds x) ∧
    Filter.Tendsto (fun n => ((B n).2 : ℝ)) Filter.atTop (nhds 0)

theorem converges_exact (x : ℚ) : BallConverges (fun _ => (x, 0)) x :=
  ⟨tendsto_const_nhds, by simpa using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))⟩

theorem converges_add {B C : ℕ → RatBall} {x y : ℝ}
    (hx : BallConverges B x) (hy : BallConverges C y) : BallConverges (fun n => B n + C n) (x + y) := by
  constructor
  · simpa only [Prod.fst_add, Rat.cast_add] using hx.1.add hy.1
  · simpa only [Prod.snd_add, Rat.cast_add, add_zero] using hx.2.add hy.2

theorem converges_mul {B C : ℕ → RatBall} {x y : ℝ}
    (hx : BallConverges B x) (hy : BallConverges C y) : BallConverges (fun n => ballMul (B n) (C n)) (x * y) := by
  constructor
  · simpa only [ballMul, Rat.cast_mul] using hx.1.mul hy.1
  · simpa only [ballMul, Rat.cast_add, Rat.cast_mul, Rat.cast_abs, mul_zero, zero_mul, add_zero]
      using ((hx.1.abs.mul hy.2).add (hy.1.abs.mul hx.2)).add (hx.2.mul hy.2)

theorem converges_pow {B : ℕ → RatBall} {x : ℝ} (hx : BallConverges B x) (n : ℕ) :
    BallConverges (fun m => ballPow (B m) n) (x ^ n) := by
  induction n with
  | zero => simpa [BallConverges, ballPow] using converges_exact 1
  | succ n ih => simpa only [ballPow, pow_succ] using converges_mul ih hx

theorem converges_eval (p : ℚ[X]) {B : ℕ → RatBall} {x : ℝ} (hx : BallConverges B x) :
    BallConverges (fun m => ballEval p (B m)) (evalReal p x) := by
  unfold ballEval evalReal
  rw [Polynomial.eval₂_eq_sum_range]
  generalize Finset.range (p.natDegree + 1) = S
  induction S using Finset.induction_on with
  | empty => simpa [BallConverges] using converges_exact 0
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact converges_add (converges_mul (converges_exact (p.coeff i)) (converges_pow hx i)) ih

theorem converges_rootBall (p : ℚ[X]) (l u : ℚ) (θ : ℝ) (hc : RootCertificate p l u θ) :
    BallConverges (rootBall p l u) θ := by
  obtain ⟨hl, hu⟩ := rootInterval_tendsto p l u θ hc
  constructor
  · have hh := (hl.add hu).div_const 2
    convert hh using 1 <;> simp [rootBall]
  · have hh := (hu.sub hl).div_const 2
    simpa [rootBall] using hh

end AlgebraicInput
end EffectiveBasis
end FairInventories
