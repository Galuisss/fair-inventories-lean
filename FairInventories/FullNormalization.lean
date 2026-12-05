import FairInventories.Basic

namespace FairInventories

namespace FullSupport

noncomputable def coinUnits {A G : Type*} (v : A → G → ℝ) (c : G) : A → G → ℝ :=
  fun i z => v i z / v i c

theorem coinUnits_self {A G : Type*} (v : A → G → ℝ) (c : G)
    (hc : ∀ i, 0 < v i c) (i : A) : coinUnits v c i c = 1 := by
  exact div_self (ne_of_gt (hc i))

theorem coinUnits_nonneg {A G : Type*} (v : A → G → ℝ) (c : G)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, 0 < v i c) (i : A) (z : G) :
    0 ≤ coinUnits v c i z := div_nonneg (hv i z) (hc i).le

theorem coinUnits_bounds {A G : Type*} (v : A → G → ℝ) (c : G)
    {η : ℝ} (hη : 0 < η) (hc : ∀ i, 0 < v i c)
    (hv : ∀ i z, v i z ≤ 1) (hlow : ∀ i z, 0 < v i z → η ≤ v i z)
    (i : A) (z : G) :
    coinUnits v c i z ≤ 1 / η ∧
      (0 < coinUnits v c i z → η ≤ coinUnits v c i z) := by
  constructor
  · unfold coinUnits
    calc
      v i z / v i c ≤ 1 / v i c := div_le_div_of_nonneg_right (hv i z) (hc i).le
      _ ≤ 1 / η := one_div_le_one_div_of_le hη (hlow i c (hc i))
  · intro hz
    have hvz : 0 < v i z := (div_pos_iff_of_pos_right (hc i)).mp hz
    have hmin := hlow i z hvz
    unfold coinUnits
    apply (le_div_iff₀ (hc i)).2
    nlinarith [hv i c]

theorem minimum_sum_witness {A G : Type*} [Fintype A] [Nonempty A]
    (v : A → G → ℝ) (c z : G)
    (hc : ∀ i, 0 < v i c) (hsum : (∑ i, v i c) ≤ ∑ i, v i z) :
    ∃ i, 1 ≤ coinUnits v c i z := by
  by_contra h
  push Not at h
  have hlt (i : A) : v i z < v i c := by
    have hi := h i
    unfold coinUnits at hi
    simpa using (div_lt_iff₀ (hc i)).mp hi
  obtain ⟨i₀⟩ := ‹Nonempty A›
  have hsumlt : (∑ i, v i z) < ∑ i, v i c :=
    Finset.sum_lt_sum (fun i _ => (hlt i).le) ⟨i₀, Finset.mem_univ i₀, hlt i₀⟩
  linarith

theorem exists_coin_witness {A G : Type*} [Fintype A] [Nonempty A]
    [Fintype G] [Nonempty G] (v : A → G → ℝ) (hv : ∀ i z, 0 < v i z) :
    ∃ c, (∀ i, 0 < v i c) ∧ ∀ z, ∃ i, 1 ≤ coinUnits v c i z := by
  obtain ⟨c, hc⟩ := Finite.exists_min (fun z => ∑ i, v i z)
  exact ⟨c, fun i => hv i c, fun z => minimum_sum_witness v c z (fun i => hv i c) (hc z)⟩

theorem coin_ratio_le {P m η : ℝ} (hη : 0 < η) (hm : η ≤ m)
    (hP : P ≤ 1 / η) : P / m ≤ 1 / η ^ 2 := by
  have hm0 : 0 < m := hη.trans_le hm
  calc
    P / m ≤ (1 / η) / η := by gcongr
    _ = 1 / η ^ 2 := by ring

theorem efx_coinUnits_iff {A G : Type*} [Fintype G]
    (v : A → G → ℝ) (c : G) (hc : ∀ i, 0 < v i c) (x : A → G → ℕ) :
    EFX (coinUnits v c) x ↔ EFX v x := by
  have he : coinUnits v c = fun i z => (1 / v i c) * v i z := by
    funext i z
    simp [coinUnits, div_eq_mul_inv, mul_comm]
  rw [he]
  simp only [EFX, util, mul_assoc, ← Finset.mul_sum, ← mul_sub,
    mul_le_mul_iff_right₀ (one_div_pos.mpr (hc _))]

theorem feasibleEFX_coinUnits_iff {A G : Type*} [Fintype A] [Fintype G]
    (v : A → G → ℝ) (c : G) (hc : ∀ i, 0 < v i c) (k : G → ℕ) :
    FeasibleEFX (coinUnits v c) k ↔ FeasibleEFX v k := by
  simp only [FeasibleEFX, efx_coinUnits_iff v c hc]

end FullSupport

end FairInventories
