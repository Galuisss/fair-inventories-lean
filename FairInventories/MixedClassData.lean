import FairInventories.MixedNormalization
import FairInventories.MixedBank

namespace FairInventories

variable {A G I : Type*} [Fintype A] [Fintype G] [Fintype I]

noncomputable def projectionClassRepresentative (v : A → G → ℝ) (J : Finset G)
    (i : Set.range (fun a => projectedUnit (v a) J)) : A := Classical.choose i.property

theorem projectionClassRepresentative_spec (v : A → G → ℝ) (J : Finset G)
    (i : Set.range (fun a => projectedUnit (v a) J)) :
    projectedUnit (v (projectionClassRepresentative v J i)) J = i.val := Classical.choose_spec i.property

theorem projected_cheapest_spec {v : G → ℝ} {J : Finset G} {c : G}
    (hc : cheapestPositive (projectedUnit v J) = some c) :
    c ∈ J ∧ 0 < v c ∧ ∀ z ∈ J, 0 < v z → v c ≤ v z := by
  have hcJ := cheapestPositive_projected_mem hc
  have hs := projectionScale_pos v J
  have hp := cheapestPositive_spec hc
  rw [projectedUnit_agree hcJ] at hp
  have hvc : 0 < v c := by nlinarith
  refine ⟨hcJ, hvc, ?_⟩
  intro z hz hvz
  have huz : 0 < projectedUnit v J z := by rw [projectedUnit_agree hz]; exact mul_pos hs hvz
  have hm := hp.2 z huz
  rw [projectedUnit_agree hz] at hm
  exact (mul_le_mul_iff_of_pos_left hs).mp hm

theorem projectionScale_le_mixedB {v : G → ℝ} {J : Finset G} {η : ℝ}
    (hη : 0 < η) (hv : ∀ z, 0 ≤ v z) (hvη : ∀ z, 0 < v z → η ≤ v z)
    (hu : projectedUnit v J ≠ 0) :
    projectionScale v J ≤ mixedB η := by
  classical
  have hp : cheapestPositive (projectedUnit v J) ≠ none := by
    intro hn
    have hpos := projectedUnit_self (projectedSize_pos_of_unit_ne_zero hu)
    have hnonpos := (cheapestPositive_none_iff _).mp hn
    have hzero : projectedUnit v J = 0 := by
      ext z
      exact le_antisymm (hnonpos z) (projectedUnit_nonneg hv J z)
    rw [hzero] at hpos
    simp at hpos
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hp
  have hcdata := projected_cheapest_spec hc
  have hn : η ≤ projectedSize v J :=
    (hvη c hcdata.2.1).trans ((le_abs_self _).trans (abs_le_projectedSize hcdata.1))
  have hs : 0 < projectedSize v J := projectedSize_pos hcdata.1 hcdata.2.1.ne'
  have hbη : 1 ≤ (mixedB η : ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil _)
  simp only [projectionScale, ite_eq_left hs]
  rw [← one_div]
  apply (div_le_iff₀ hs).2
  have hm := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (mixedB η) : (0 : ℝ) ≤ mixedB η)
  nlinarith

theorem cheapest_floor_le_mixedB {v : G → ℝ} {J : Finset G} {η : ℝ} {c : G}
    (hη : 0 < η) (hvη : ∀ z, 0 < v z → η ≤ v z)
    (hc : cheapestPositive (projectedUnit v J) = some c) : ⌊1 / v c⌋₊ ≤ mixedB η := by
  have hp := (projected_cheapest_spec hc).2.1
  have hfloor : (⌊1 / v c⌋₊ : ℝ) ≤ 1 / v c := Nat.floor_le (by positivity)
  have hratio : 1 / v c ≤ 1 / η := div_le_div_of_nonneg_left zero_le_one hη (hvη c hp)
  exact_mod_cast hfloor.trans (hratio.trans (Nat.le_ceil _))

theorem exists_projection_class_cheapest (v : A → G → ℝ) (J : Finset G)
    (hv : ∀ a z, 0 ≤ v a z) (hn : ∀ a, projectedUnit (v a) J ≠ 0) :
    ∃ h : Set.range (fun a => projectedUnit (v a) J) → G,
      ∀ i, cheapestPositive i.val = some (h i) := by
  have he : ∀ i : Set.range (fun a => projectedUnit (v a) J), ∃ c, cheapestPositive i.val = some c := by
    intro i
    obtain ⟨a, ha⟩ := i.property
    apply Option.ne_none_iff_exists'.mp
    intro hnone
    have hnp := (cheapestPositive_none_iff _).mp hnone
    apply hn a
    ext z
    have hp : 0 ≤ i.val z := by rw [← ha]; exact projectedUnit_nonneg (hv a) J z
    have heq : i.val z = 0 := le_antisymm (hnp z) hp
    simpa [ha] using heq
  choose h hh using he
  exact ⟨h, hh⟩

theorem exists_class_bank (r : I → G → ℝ) (u : A → G → ℝ) (f : A → I)
    (scale : A → ℝ) (J : Set G) (l : G → ℕ) (L : ℕ)
    (hr : ∀ i z, 0 ≤ r i z) (hs : ∀ a, 0 < scale a)
    (hagree : ∀ a z, z ∈ J → u a z = scale a * r (f a) z)
    (hl : ∀ z ∉ J, l z = 0)
    (hquota : ∀ i, L ≤ ∑ z, if 0 < r i z then l z else 0) :
    ∃ bank : A → G → ℕ, EF u bank ∧
      (∀ a i, f a = f i → bank a = bank i) ∧
      (∀ a, (∑ z, bank a z) = L) ∧
      (∀ a z, 0 < bank a z → z ∈ J ∧ 0 < u a z) ∧
      ∀ z, allocated bank z ≤ Fintype.card A * l z := by
  classical
  choose B hB using fun i => exists_positive_quota_bundle (r i) l L (hr i) (hquota i)
  let bank : A → G → ℕ := fun a => B (f a)
  have hsupport (a : A) (z : G) (hz : 0 < bank a z) : z ∈ J := by
    have hle := (hB (f a)).1 z
    change B (f a) z ≤ l z at hle
    by_contra hn
    rw [hl z hn] at hle
    change 0 < B (f a) z at hz
    omega
  have hutil (a i : A) : util (u a) (bank i) = scale a * util (r (f a)) (bank i) := by
    rw [← util_row_scale]
    exact util_eq_on_positive_support _ _ _ (fun z hz => hagree a z (hsupport i z hz))
  refine ⟨bank, ?_, ?_, ?_, ?_, ?_⟩
  · intro a i
    rw [hutil, hutil]
    apply mul_le_mul_of_nonneg_left _ (hs a).le
    exact (hB (f a)).2.2.2 (B (f i)) (hB (f i)).1 (hB (f i)).2.1.le
  · intro a i hai; simp [bank, hai]
  · intro a; exact (hB (f a)).2.1
  · intro a z hz
    have hzJ := hsupport a z hz
    refine ⟨hzJ, ?_⟩
    rw [hagree a z hzJ]
    exact mul_pos (hs a) ((hB (f a)).2.2.1 z hz)
  · intro z
    calc
      _ ≤ ∑ _a : A, l z := Finset.sum_le_sum fun a _ => (hB (f a)).1 z
      _ = _ := by simp

end FairInventories
