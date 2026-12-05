import FairInventories.FullBinary

namespace FairInventories

namespace FullSupport

theorem residual_floor_prices {A : Type*} [Fintype A] [Nonempty A]
    (value : A → ℝ) {δ : ℝ} (hv : ∀ i, 0 ≤ value i)
    (hspan : ∀ i j, |value i - value j| ≤ δ) :
    ∃ f : ℤ, 0 ≤ f ∧ ∀ i, 0 ≤ value i - f ∧ value i - f < 1 + δ := by
  obtain ⟨w, hw⟩ := Finite.exists_min value
  let f := ⌊value w⌋
  have hf0 : 0 ≤ f := Int.floor_nonneg.mpr (hv w)
  have hfloor := Int.floor_le (value w)
  have hceil := Int.lt_floor_add_one (value w)
  refine ⟨f, hf0, ?_⟩
  intro i
  have hwi := hw i
  have hsp := (abs_le.mp (hspan i w)).2
  constructor <;> linarith

theorem uniform_price_remainders {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (value h : A → ℝ) {m δ f : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ)
    (hh : ∀ i, m ≤ h i)
    (hspanValue : ∀ i j, |value i - value j| ≤ δ)
    (hspanPayment : ∀ i j, |h i - h j| ≤ δ)
    (hresidual : ∀ i, 0 ≤ value i - f ∧ value i - f ≤ 1 + δ)
    {r : ℕ} (hr : r < Fintype.card A) :
    ∃ (S : Finset A) (π : ℝ), S.card = r ∧ (0 ≤ π ∧ π ≤ (1 + δ) / m) ∧
      (∀ i j,
        (if j ∈ S then (value i - f) / h i - π else 0) ≤
          (if i ∈ S then (value i - f) / h i - π else 0)) ∧
      (∀ i ∈ S, 0 ≤ value i - f - h i * π ∧
        value i - f - h i * π ≤ δ * (1 + (1 + δ) / m) ∧ h i * π ≤ 1 + δ) := by
  classical
  let bid (i : A) := (value i - f) / h i
  let L := (1 + δ) / m
  have hp (i : A) : 0 < h i := hm.trans_le (hh i)
  have hbid (i : A) : 0 ≤ bid i ∧ bid i ≤ L := by
    constructor
    · exact div_nonneg (hresidual i).1 (hp i).le
    · calc
        _ ≤ (1 + δ) / h i := div_le_div_of_nonneg_right (hresidual i).2 (hp i).le
        _ ≤ L := by dsimp [L]; gcongr; exact hh i
  by_cases hr0 : r = 0
  · refine ⟨∅, 0, by simp [hr0], ⟨le_rfl, by positivity⟩, ?_, ?_⟩
    · intro i j; simp
    · simp
  · have hI : (Finset.univ : Finset A).Nonempty := Finset.univ_nonempty
    obtain ⟨S, π, hScard, hπ, hnet, _⟩ := binary_awards bid Finset.univ hI
      (fun i _ => by rw [abs_of_nonneg (hbid i).1]; exact (hbid i).2) hr.le
    have hSpos : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSuniv : S ≠ Finset.univ := by
      intro h
      have hcard' : S.card = Fintype.card A := by simp [h]
      omega
    obtain ⟨w, hwS⟩ : ∃ w : A, w ∉ S := by
      by_contra h
      push Not at h
      apply hSuniv
      exact Finset.eq_univ_of_forall h
    obtain ⟨buyer, hbuyer⟩ := hSpos
    have hwNet := hnet w (Finset.mem_univ _) buyer
    simp only [hwS, hbuyer, reduceIte] at hwNet
    have hwπ : bid w ≤ π := by linarith
    have hπ0 : 0 ≤ π := (hbid w).1.trans hwπ
    have hπL : π ≤ L := (le_abs_self π).trans hπ
    refine ⟨S, π, hScard, ⟨hπ0, hπL⟩, (fun i j => hnet i (Finset.mem_univ _) j), ?_⟩
    intro i hi
    have hiNet := hnet i (Finset.mem_univ _) w
    simp only [hi, hwS, reduceIte] at hiNet
    have hiπ : π ≤ bid i := by linarith
    have hiMul := mul_le_mul_of_nonneg_left hiπ (hp i).le
    have hiBid : h i * bid i = value i - f := by dsimp [bid]; field_simp [ne_of_gt (hp i)]
    have hwBid : h w * bid w = value w - f := by dsimp [bid]; field_simp [ne_of_gt (hp w)]
    have hwMul := mul_le_mul_of_nonneg_left hwπ (hp i).le
    have hval := (abs_le.mp (hspanValue i w)).2
    have hpay := (abs_le.mp (hspanPayment w i)).2
    have hpayMul := mul_le_mul_of_nonneg_right hpay (hbid w).1
    have hδMul := mul_le_mul_of_nonneg_left (hbid w).2 hδ
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · dsimp [L] at hδMul
      nlinarith
    · linarith [(hresidual i).2]

end FullSupport

end FairInventories
