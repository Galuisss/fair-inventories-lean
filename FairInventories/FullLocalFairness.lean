import FairInventories.FullClassLedger
import FairInventories.FullPhysical
import FairInventories.FullSignedSettlement

namespace FairInventories.FullSupport

open StableEF
variable {A G : Type*} [Fintype G] [DecidableEq G]

/-- Physical sources of a settled class bundle give all EFX deletions. -/
theorem settledBundle_efx_sources (a : A → G → ℝ) (h : A → ℝ) (M : G → ℕ)
    (batch common purchases : A → G → ℕ) (c b : G) (X charge H shift : ℤ)
    (level face q : A → ℤ) (trade : A → G → ℤ) (α ℓ : A → ℝ) (d : A → G → ℝ)
    (hh : ∀ i, 0 < h i ∧ h i ≤ 1) (hc : ∀ i, a i c = 1) (hb : ∀ i, a i b = h i)
    (ha : ∀ i z, 0 ≤ a i z)
    (pref : ∀ i j,
      util (a i) (batch j + common j + purchases j) - face j - h i * α j ≤
        util (a i) (batch i + common i + purchases i) - face i - h i * α i)
    (option : ∀ i j, (level j : ℝ) / h i - ℓ j ≤ (level i : ℝ) / h i - ℓ i)
    (effect : ∀ i j,
      (∑ z, (a i z / h i - 1) * ((trade j z : ℝ) - (trade i z : ℝ))) =
        ∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ)))
    (settle : ∀ i j, ((q j : ℝ) + α j + ℓ j) - ((q i : ℝ) + α i + ℓ i) +
      (∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ))) ≤ 1 - deviation d i)
    (trade_support : ∀ i z, trade i z ≠ 0 → 0 < M z)
    (base_price : ∀ i z, 0 < M z → h i * (1 - deviation d i) ≤ a i z)
    (batch_deletion : ∀ i j z, 0 < batch j z →
      util (a i) (batch j + common j + purchases j) - face j - h i * α j - a i z ≤
        util (a i) (batch i + common i + purchases i) - face i - h i * α i - h i)
    (common_protected : ∀ i j z, 0 < common j z →
      ((q j : ℝ) + α j + ℓ j) - ((q i : ℝ) + α i + ℓ i) +
        (∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ))) ≤ 0)
    (purchase_price : ∀ i j z, 0 < purchases j z → h i * (1 - deviation d i) ≤ a i z) :
    ∀ i j z,
      0 < settledBundle M (fun i => batch i + common i + purchases i) 0 c b X charge H shift level face q trade j z →
      intUtil (a i) (settledBundle M (fun i => batch i + common i + purchases i) 0 c b X charge H shift level face q trade j) - a i z ≤
        intUtil (a i) (settledBundle M (fun i => batch i + common i + purchases i) 0 c b X charge H shift level face q trade i) := by
  classical
  apply settledBundle_efx a h M (fun i => batch i + common i + purchases i) 0
    c b X charge H shift level face q trade α ℓ 0 (deviation d)
    (fun i => (hh i).1) hc hb ha (deviation_nonneg d)
  · intro i j
    simp
  · exact pref
  · exact option
  · intro i j
    simpa only [Pi.zero_apply, add_zero, effect] using settle i j
  · intro i j z hz
    rcases settledBundle_positive_source M (fun i => batch i + common i + purchases i) 0
      c b X charge H shift level face q trade trade_support j z hz with hzc | hzb | hM | hB | hp
    · left
      rw [hzc, hc]
      nlinarith [deviation_nonneg d i, (hh i).1, (hh i).2]
    · left
      rw [hzb, hb]
      nlinarith [deviation_nonneg d i, (hh i).1]
    · exact Or.inl (base_price i z hM)
    · change 0 < batch j z + common j z + purchases j z at hB
      by_cases hbatch : 0 < batch j z
      · exact Or.inr (Or.inl (batch_deletion i j z hbatch))
      by_cases hcommon : 0 < common j z
      · right; right; left
        have h := common_protected i j z hcommon
        have hm := mul_le_mul_of_nonneg_left h (hh i).1.le
        simp only [Pi.zero_apply, add_zero, effect]
        linarith [ha i z]
      · left
        exact purchase_price i j z (by omega)
    · simp at hp

end FairInventories.FullSupport
