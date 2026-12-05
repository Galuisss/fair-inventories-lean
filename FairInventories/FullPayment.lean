import FairInventories.FullBudget

namespace FairInventories

namespace FullSupport

theorem exists_payment_type {A G : Type*} [DecidableEq G]
    (a : A → G → ℝ) (rep : A) (S : Finset G) (c : G) {m δ : ℝ}
    (hc : c ∈ S) (hcoin : ∀ i, a i c = 1)
    (hpositive : ∀ i z, z ∈ S → 0 < a i z → m ≤ a i z)
    (hsupport : ∀ i z, z ∈ S → (0 < a i z ↔ 0 < a rep z))
    (hspan : ∀ i j z, z ∈ S → |a i z - a j z| ≤ δ) :
    ∃ b ∈ S,
      (∀ i, m ≤ a i b ∧ a i b ≤ 1) ∧
      (∀ i j, |a i b - a j b| ≤ δ) ∧
      (∀ i z, z ∈ S → 0 < a i z → a i b - 2 * δ ≤ a i z) := by
  classical
  let candidates := S.filter fun z => 0 < a rep z
  have hnonempty : candidates.Nonempty := ⟨c, by simp [candidates, hc, hcoin]⟩
  obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_min_image candidates (a rep) hnonempty
  obtain ⟨hb₀S, hb₀pos⟩ := Finset.mem_filter.mp hb₀
  have hb₀i (i : A) : 0 < a i b₀ := (hsupport i b₀ hb₀S).mpr hb₀pos
  have hmin' (i : A) (z : G) (hz : z ∈ S) (hp : 0 < a i z) : a rep b₀ ≤ a rep z :=
    hmin z (Finset.mem_filter.mpr ⟨hz, (hsupport i z hz).mp hp⟩)
  by_cases hcheap : a rep b₀ + δ ≤ 1
  · refine ⟨b₀, hb₀S, ?_, fun i j => hspan i j b₀ hb₀S, ?_⟩
    · intro i
      have h := (abs_le.mp (hspan i rep b₀ hb₀S)).2
      exact ⟨hpositive i b₀ hb₀S (hb₀i i), by linarith⟩
    · intro i z hz hp
      have hb := (abs_le.mp (hspan i rep b₀ hb₀S)).2
      have hz' := (abs_le.mp (hspan rep i z hz)).2
      linarith [hmin' i z hz hp]
  · refine ⟨c, hc, ?_, fun i j => hspan i j c hc, ?_⟩
    · intro i
      exact ⟨hpositive i c hc (by rw [hcoin]; norm_num), (hcoin i).le⟩
    · intro i z hz hp
      have hz' := (abs_le.mp (hspan rep i z hz)).2
      rw [hcoin]
      linarith [hmin' i z hz hp]

theorem payment_relative_error {price value m δ : ℝ} (hm : 0 < m)
    (hprice : m ≤ price) (hδ : 0 ≤ δ) (hnear : |value - price| ≤ 2 * δ) :
    |value / price - 1| ≤ 2 * δ / m := by
  have hp : 0 < price := hm.trans_le hprice
  have heq : value / price - 1 = (value - price) / price := by field_simp
  rw [heq, abs_div, abs_of_pos hp]
  calc
    |value - price| / price ≤ (2 * δ) / price := div_le_div_of_nonneg_right hnear hp.le
    _ ≤ 2 * δ / m := by gcongr

theorem near_cheapest_prices {A G : Type*} (a : A → G → ℝ) (price : A → ℝ)
    {δ : ℝ} (S : Set G)
    (hspan : ∀ i j z, z ∈ S → |a i z - a j z| ≤ δ)
    (hprice : ∀ i j, |price i - price j| ≤ δ)
    (hcheap : ∀ i z, z ∈ S → 0 < a i z → price i - 2 * δ ≤ a i z)
    (hsupport : ∀ i j z, z ∈ S → (0 < a i z ↔ 0 < a j z))
    {z : G} (hz : z ∈ S) (hunder : ∃ j, 0 < a j z ∧ a j z < price j) :
    ∀ i, |a i z - price i| ≤ 2 * δ := by
  obtain ⟨j, hjpos, hjunder⟩ := hunder
  intro i
  have hiPos := (hsupport i j z hz).mpr hjpos
  have hlow := hcheap i z hz hiPos
  have hval := (abs_le.mp (hspan i j z hz)).2
  have hpr := (abs_le.mp (hprice j i)).2
  apply abs_le.mpr
  constructor <;> linarith

noncomputable def maxRelativeError {A G : Type*} [Fintype A] [Nonempty A]
    (a : A → G → ℝ) (price : A → ℝ) (z : G) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |a i z / price i - 1|)

theorem sum_max_relative_error {A Z : Type*} [Fintype A] [Nonempty A] [Fintype Z]
    (a : A → Z → ℝ) (price : A → ℝ) {t : ℕ} {m : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hcard : Fintype.card Z ≤ t)
    (hprice : ∀ i, m ≤ price i)
    (hnear : ∀ i z, |a i z - price i| ≤ 2 * delta t m) :
    (∑ z, maxRelativeError a price z) ≤ 1 / 64 := by
  have hd := delta_pos ht hm
  have hmax (z : Z) : maxRelativeError a price z ≤ 2 * delta t m / m := by
    apply Finset.sup'_le
    intro i _
    exact payment_relative_error hm (hprice i) hd.le (hnear i z)
  calc
    _ ≤ ∑ _z : Z, 2 * delta t m / m := Finset.sum_le_sum fun z _ => hmax z
    _ = Fintype.card Z * (2 * delta t m / m) := by simp
    _ ≤ (t : ℝ) * (2 * delta t m / m) := by gcongr
    _ = 1 / 64 := by
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      unfold delta
      field_simp
      norm_num

theorem exists_constant_payment_type {A G : Type*} [DecidableEq G]
    (a : A → G → ℝ) (rep : A) (S : Finset G) (c : G) {m δ : ℝ}
    (hc : c ∈ S) (hcoin : ∀ i, a i c = 1)
    (hpositive : ∀ i z, z ∈ S → 0 < a i z → m ≤ a i z)
    (hspan : ∀ i j z, z ∈ S → |a i z - a j z| ≤ δ)
    (hqualify : ∀ z, z ∈ S → (¬∀ i, a i z = a rep z) → ∃ i, 1 ≤ a i z) :
    ∃ b ∈ S, (∀ i, a i b = a rep b) ∧ (m ≤ a rep b ∧ a rep b ≤ 1) ∧
      (∀ i z, z ∈ S → 0 < a i z → a rep b - δ ≤ a i z) := by
  classical
  let candidates := S.filter fun z => 0 < a rep z ∧ ∀ i, a i z = a rep z
  have hnonempty : candidates.Nonempty := ⟨c, by simp [candidates, hc, hcoin]⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image candidates (a rep) hnonempty
  obtain ⟨hbS, hbpos, hbconstant⟩ := Finset.mem_filter.mp hb
  have hcand : c ∈ candidates := by simp [candidates, hc, hcoin]
  have hb1 : a rep b ≤ 1 := by simpa only [hcoin] using hmin c hcand
  refine ⟨b, hbS, hbconstant, ⟨hpositive rep b hbS hbpos, hb1⟩, ?_⟩
  intro i z hz hp
  have hδ : 0 ≤ δ := by simpa using hspan rep rep c hc
  by_cases hconstant : ∀ i, a i z = a rep z
  · have hzcand : z ∈ candidates := by
      apply Finset.mem_filter.mpr
      exact ⟨hz, by simpa only [hconstant i] using hp, hconstant⟩
    have hminz := hmin z hzcand
    rw [hconstant i]
    linarith
  · obtain ⟨j, hj⟩ := hqualify z hz hconstant
    have hsp := (abs_le.mp (hspan j i z hz)).2
    linarith

end FullSupport

end FairInventories
