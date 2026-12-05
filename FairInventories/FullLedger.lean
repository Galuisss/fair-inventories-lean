import FairInventories.FullBudget

namespace FairInventories

namespace FullSupport

noncomputable def paymentCorrection {G : Type*} [Fintype G] [DecidableEq G]
    (b : G) (trade : G → ℝ) : G → ℝ := trade - Pi.single b (∑ z, trade z)

theorem payment_correction_value {G : Type*} [Fintype G] [DecidableEq G]
    (a trade : G → ℝ) (b : G) :
    a ⬝ᵥ paymentCorrection b trade = ∑ z, (a z - a b) * trade z := by
  unfold paymentCorrection
  rw [dotProduct_sub, dotProduct_single]
  simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem payment_correction_units {G : Type*} [Fintype G] [DecidableEq G]
    (a trade : G → ℝ) (b : G) {h : ℝ} (hh : 0 < h) (hab : a b = h) :
    (a ⬝ᵥ paymentCorrection b trade) / h = ∑ z, (a z / h - 1) * trade z := by
  rw [payment_correction_value, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  rw [hab]
  field_simp

theorem residual_ledger_identity {G : Type*} [Fintype G]
    (a B trade : G → ℝ) (X u g face h income Q ab : ℝ) :
    X + u - face - g + a ⬝ᵥ B + ab * Q + (∑ z, (a z - ab) * trade z) =
      (X + u - g + h * (income + Q)) +
      (a ⬝ᵥ B - face - h * income) + (ab - h) * Q +
      (∑ z, (a z - ab) * trade z) := by ring

theorem cross_ledger_margin {t : ℕ} {m e X ui uj Ti Tj Ai Aj Pj Si Sj extra cover : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (he : 0 ≤ e)
    (hui : 0 ≤ ui) (huj : uj ≤ 1)
    (hTi : |Ti - X - ui| ≤ chargeError t m + 4)
    (hTj : |Tj - X - uj| ≤ chargeError t m + 4)
    (hAi : 0 ≤ Ai)
    (hAj : Aj ≤ (e + 2 * delta t m) * residualBound t / m +
      t * delta t m * (1 + (1 + delta t m) / m) + t * e + extra)
    (hPj : Pj ≤ ((residualBound t + 1) / m + t + 3) * e)
    (hSi : -1 < Si) (hSj : Sj < 1 + 20 * t * e)
    (hextra : extra ≤ cover) :
    (Tj + Aj + Pj + Sj) - (Ti + Ai + Si) < separation t m + slope t m * e + cover := by
  obtain ⟨hTilo, _⟩ := abs_le.mp hTi
  obtain ⟨_, hTjhi⟩ := abs_le.mp hTj
  have hraw : (Tj + Aj + Pj + Sj) - (Ti + Ai + Si) <
      11 + 2 * chargeError t m + 2 * delta t m * residualBound t / m +
      t * delta t m * (1 + (1 + delta t m) / m) +
      (residualBound t / m + t + (residualBound t + 1) / m + t + 3 + 20 * t) * e + extra := by
    ring_nf at hAj hPj hSj ⊢
    linarith
  have hsep := separation_coefficient ht hm he
  linarith

end FullSupport

end FairInventories
