import FairInventories.Basic

namespace FairInventories

variable {G : Type*} [Fintype G]

theorem exists_positive_quota_bundle (v : G → ℝ) (l : G → ℕ) (L : ℕ)
    (hv : ∀ z, 0 ≤ v z)
    (hquota : L ≤ ∑ z, if 0 < v z then l z else 0) :
    ∃ x : G → ℕ, x ≤ l ∧ (∑ z, x z) = L ∧ (∀ z, 0 < x z → 0 < v z) ∧
      ∀ y : G → ℕ, y ≤ l → (∑ z, y z) ≤ L → util v y ≤ util v x := by
  classical
  let S : Set (G → ℕ) := {x | x ≤ l ∧ (∑ z, x z) ≤ L ∧ ∀ z, 0 < x z → 0 < v z}
  have hfinite : S.Finite := Set.finite_Iic l |>.subset (fun _ hx => hx.1)
  have hnonempty : hfinite.toFinset.Nonempty := by
    refine ⟨0, hfinite.mem_toFinset.mpr ?_⟩
    simp [S]
  obtain ⟨x, hxmem, hmax⟩ := Finset.exists_max_image hfinite.toFinset (util v) hnonempty
  obtain ⟨hxl, hxL, hxpos⟩ := hfinite.mem_toFinset.mp hxmem
  have hxcount : (∑ z, x z) = L := by
    by_contra hne
    have hlt : (∑ z, x z) < L := lt_of_le_of_ne hxL hne
    have hslack : ∃ z, 0 < v z ∧ x z < l z := by
      by_contra! hno
      have hsum : (∑ z, if 0 < v z then l z else 0) ≤ ∑ z, x z := by
        apply Finset.sum_le_sum
        intro z _
        split_ifs with hz
        · exact hno z hz
        · exact Nat.zero_le _
      omega
    obtain ⟨z, hvz, hxlz⟩ := hslack
    let y : G → ℕ := x + Pi.single z 1
    have hy : y ∈ S := by
      refine ⟨?_, ?_, ?_⟩
      · intro j
        by_cases hj : j = z
        · subst j; simp only [y, Pi.add_apply, Pi.single_eq_same]; omega
        · simpa [y, hj] using hxl j
      · have hs : ∑ j, y j = (∑ j, x j) + 1 := by simp [y, Finset.sum_add_distrib]
        omega
      · intro j hj
        by_cases hjz : j = z
        · subst j; exact hvz
        · apply hxpos j
          simpa [y, hjz] using hj
    have hbetter : util v x < util v y := by
      have he : util v y = util v x + v z := by
        dsimp [y]
        rw [util_add]
        congr 1
        simp [util, Pi.single_apply]
      rw [he]
      linarith
    exact hbetter.not_ge (hmax y (hfinite.mem_toFinset.mpr hy))
  refine ⟨x, hxl, hxcount, hxpos, ?_⟩
  intro y hyl hyL
  let f : G → ℕ := fun z => if 0 < v z then y z else 0
  have hf : f ∈ S := by
    refine ⟨?_, ?_, ?_⟩
    · intro z
      by_cases hz : 0 < v z <;> simp [f, hz, hyl z]
    · have hsum : (∑ z, f z) ≤ ∑ z, y z := by
        apply Finset.sum_le_sum
        intro z _
        dsimp [f]
        split_ifs <;> omega
      exact hsum.trans hyL
    · intro z hz
      by_contra h
      simp [f, h] at hz
  have huf : util v f = util v y := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : 0 < v z
    · simp [f, hz]
    · have hzero : v z = 0 := le_antisymm (not_lt.mp hz) (hv z)
      simp [hzero]
  rw [← huf]
  exact hmax f (hfinite.mem_toFinset.mpr hf)

theorem exists_common_positive_bank {A : Type*} [Fintype A]
    (v : A → G → ℝ) (l : G → ℕ) (L : ℕ)
    (hv : ∀ a z, 0 ≤ v a z)
    (hquota : ∀ a, L ≤ ∑ z, if 0 < v a z then l z else 0) :
    ∃ x : A → G → ℕ, EF v x ∧
      (∀ a, (∑ z, x a z) = L) ∧
      (∀ a z, 0 < x a z → 0 < v a z) ∧
      ∀ z, (∑ a, x a z) ≤ Fintype.card A * l z := by
  classical
  choose x hx using fun a => exists_positive_quota_bundle (v a) l L (hv a) (hquota a)
  refine ⟨x, ?_, fun a => (hx a).2.1, fun a => (hx a).2.2.1, ?_⟩
  · intro a b
    exact (hx a).2.2.2 (x b) (hx b).1 (hx b).2.1.le
  · intro z
    calc
      _ ≤ ∑ _a : A, l z := Finset.sum_le_sum fun a _ => (hx a).1 z
      _ = _ := by simp

theorem positive_bank_value_lower (v : G → ℝ) (x : G → ℕ) (L : ℕ) (η : ℝ)
    (hcount : (∑ z, x z) = L) (hprices : ∀ z, 0 < x z → η ≤ v z) :
    η * L ≤ util v x := by
  calc
    η * (L : ℝ) = ∑ z, η * x z := by rw [← Finset.mul_sum, ← Nat.cast_sum, hcount]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : 0 < x z
      · exact mul_le_mul_of_nonneg_right (hprices z hz) (Nat.cast_nonneg _)
      · have hzero : x z = 0 := by omega
        simp [hzero]

end FairInventories
