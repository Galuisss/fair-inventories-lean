import FairInventories.Basic

namespace FairInventories

namespace FullSupport

noncomputable def batchFace (k : ℕ) (p : ℝ) : ℤ := ⌊(k : ℝ) * p⌋ - 1

theorem batch_face_bounds {k : ℕ} {p : ℝ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    (k : ℝ) - 1 ≤ batchFace k p ∧
      1 ≤ (k : ℝ) * p - batchFace k p ∧
      (k : ℝ) * p - batchFace k p < 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkfloor : (k : ℤ) ≤ ⌊(k : ℝ) * p⌋ := by
    apply Int.le_floor.mpr
    push_cast
    nlinarith
  have hkfloor' : (k : ℝ) ≤ (⌊(k : ℝ) * p⌋ : ℤ) := by exact_mod_cast hkfloor
  have hlo := Int.floor_le ((k : ℝ) * p)
  have hhi := Int.lt_floor_add_one ((k : ℝ) * p)
  dsimp [batchFace]
  push_cast
  exact ⟨by linarith, by linarith, by linarith⟩

theorem batch_face_nonneg {k : ℕ} {p : ℝ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    0 ≤ batchFace k p := by
  have h := (batch_face_bounds hk hp).1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact_mod_cast (show (0 : ℝ) ≤ batchFace k p by linarith)

theorem batch_pricing {A : Type*} [Fintype A] [Nonempty A]
    (a h : A → ℝ) {k : ℕ} {p : ℝ}
    (hk : 1 ≤ k) (hp : 1 ≤ p)
    (hh : ∀ i, 0 < h i ∧ h i ≤ 1)
    (ha : ∀ i, a i ≤ p) (hmax : ∃ i, a i = p) :
    ∃ (winner : A) (s : ℝ),
      1 ≤ s ∧
      (k : ℝ) * a winner = batchFace k p + h winner * s ∧
      (k : ℝ) * a winner - batchFace k p < 2 ∧
      (∀ i, (k : ℝ) * a i ≤ batchFace k p + h i * s) ∧
      (∀ i, (k : ℝ) * a i - a i ≤ batchFace k p + h i * (s - 1)) := by
  obtain ⟨winner, hw⟩ := Finite.exists_max
    (fun i => ((k : ℝ) * a i - batchFace k p) / h i)
  let s := ((k : ℝ) * a winner - batchFace k p) / h winner
  have hsmax (i : A) : ((k : ℝ) * a i - batchFace k p) / h i ≤ s := hw i
  have hprice (i : A) : (k : ℝ) * a i ≤ batchFace k p + h i * s := by
    have hb := (div_le_iff₀ (hh i).1).mp (hsmax i)
    nlinarith
  have hwprice : (k : ℝ) * a winner = batchFace k p + h winner * s := by
    dsimp [s]
    field_simp [ne_of_gt (hh winner).1]
    ring
  have hface := batch_face_bounds hk hp
  obtain ⟨maxBidder, hmaxBidder⟩ := hmax
  have hs : 1 ≤ s := by
    have hi := hprice maxBidder
    rw [hmaxBidder] at hi
    have hp' := (hh maxBidder).2
    by_contra hs'
    have hlt : h maxBidder * s < 1 := by
      calc
        h maxBidder * s < h maxBidder * 1 :=
          mul_lt_mul_of_pos_left (lt_of_not_ge hs') (hh maxBidder).1
        _ ≤ 1 := by simpa using hp'
    linarith [hface.2.1]
  have hwres : (k : ℝ) * a winner - batchFace k p < 2 := by
    have hi := mul_le_mul_of_nonneg_left (ha winner) (show (0 : ℝ) ≤ k by positivity)
    linarith [hface.2.2]
  refine ⟨winner, s, hs, hwprice, hwres, hprice, ?_⟩
  intro i
  by_cases hai : h i ≤ a i
  · nlinarith [hprice i]
  · have hai1 : a i ≤ 1 := le_trans (le_of_not_ge hai) (hh i).2
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hb := mul_le_mul_of_nonneg_left hai1 (show 0 ≤ (k : ℝ) - 1 by linarith)
    have hpay : 0 ≤ h i * (s - 1) := mul_nonneg (hh i).1.le (by linarith)
    nlinarith [hface.1]

end FullSupport

end FairInventories
