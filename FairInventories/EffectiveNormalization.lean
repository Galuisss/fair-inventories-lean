import FairInventories.EffectiveRootCosets
import FairInventories.EffectiveLocalSlice

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators
open StableEF AlgebraicInput

variable {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]

variable (D : RootData)

def rowL1 (v : A → G → RootField D) (H : Finset G) (a : A) : RootField D := ∑ z ∈ H, |v a z|

def rowScale (v : A → G → RootField D) (H : Finset G) (a : A) : RootField D :=
  if rowL1 D v H a = 0 then 1 else rowL1 D v H a

def normalizeRows (v : A → G → RootField D) (H : Finset G) : A → G → RootField D :=
  fun a z => v a z / rowScale D v H a

def projectedRow (v : A → G → RootField D) (H : Finset G) (a : A) : G → RootField D :=
  fun z => if z ∈ H then v a z else 0

theorem rowScale_pos (v : A → G → RootField D) (H : Finset G) (a : A) : 0 < rowScale D v H a := by
  have hnonneg : 0 ≤ rowL1 D v H a := Finset.sum_nonneg fun _ _ => abs_nonneg _
  dsimp [rowScale]
  split_ifs with hz
  · exact one_pos
  · exact lt_of_le_of_ne hnonneg (Ne.symm hz)

theorem normalized_row_relation (v : A → G → RootField D) (H : Finset G) (a : A) (z : G) :
    v a z = rowScale D v H a * normalizeRows D v H a z := by
  dsimp [normalizeRows]
  field_simp [(rowScale_pos D v H a).ne']

theorem normalized_rowL1 (v : A → G → RootField D) (H : Finset G) (a : A) :
    rowL1 D (normalizeRows D v H) H a = 0 ∨ rowL1 D (normalizeRows D v H) H a = 1 := by
  have heq : rowL1 D (normalizeRows D v H) H a = rowL1 D v H a / rowScale D v H a := by
    simp only [rowL1, normalizeRows, abs_div, abs_of_pos (rowScale_pos D v H a), Finset.sum_div]
  rw [heq]
  dsimp [rowScale]
  split_ifs with hz
  · simp [hz]
  · simp [hz]

theorem embed_abs (x : RootField D) : embed D |x| = |embed D x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, abs_of_nonneg (by simpa only [map_zero] using (strictMono_embed D).monotone hx)]
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [abs_of_neg hx', map_neg, abs_of_neg (by simpa only [map_zero] using strictMono_embed D hx')]

theorem normalized_projected_L1 (v : A → G → RootField D) (H : Finset G) (a : A) :
    (∑ z, |embed D (projectedRow D (normalizeRows D v H) H a z)|) = 0 ∨
      (∑ z, |embed D (projectedRow D (normalizeRows D v H) H a z)|) = 1 := by
  have heq : (∑ z, |embed D (projectedRow D (normalizeRows D v H) H a z)|) =
      embed D (rowL1 D (normalizeRows D v H) H a) := by
    simp [projectedRow, rowL1, map_sum, embed_abs, apply_ite]
  rcases normalized_rowL1 D v H a with h | h <;> simp [heq, h]

theorem l1_zero_iff (u : G → ℝ) : (∑ z, |u z|) = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext z
    have hh : |u z| = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp h z (Finset.mem_univ z)
    exact abs_eq_zero.mp hh
  · intro h; simp [h]

theorem l1_unit_group_iff (u : A → G → ℝ) (hu : ∀ a, (∑ z, |u a z|) = 0 ∨ (∑ z, |u a z|) = 1)
    (a b : A) : valuationGroupOf u a = valuationGroupOf u b ↔ u a = u b := by
  constructor
  · intro hab
    obtain ⟨c, hc, hrow⟩ := Quotient.exact hab
    by_cases hb : u b = 0
    · ext z; simp [hrow z, hb]
    · have ha : u a ≠ 0 := by
        intro ha
        apply hb
        ext z
        have he := hrow z
        simp only [ha, Pi.zero_apply] at he
        exact (mul_eq_zero.mp he.symm).resolve_left hc.ne'
      have hna : (∑ z, |u a z|) = 1 := (hu a).resolve_left (mt (l1_zero_iff _).mp ha)
      have hnb : (∑ z, |u b z|) = 1 := (hu b).resolve_left (mt (l1_zero_iff _).mp hb)
      have hsum : (∑ z, |u a z|) = c * ∑ z, |u b z| := by
        simp only [hrow, abs_mul, abs_of_pos hc, Finset.mul_sum]
      rw [hna, hnb, mul_one] at hsum
      ext z
      simpa only [← hsum, one_mul] using hrow z
  · intro h
    exact Quotient.sound ⟨1, one_pos, fun z => by simp [h]⟩

theorem normalized_group_iff (v : A → G → RootField D) (H : Finset G) (a b : A) :
    valuationGroupOf (projectProfile (fun a z => embed D (normalizeRows D v H a z)) H) a =
      valuationGroupOf (projectProfile (fun a z => embed D (normalizeRows D v H a z)) H) b ↔
      projectedRow D (normalizeRows D v H) H a = projectedRow D (normalizeRows D v H) H b := by
  have heq : projectProfile (fun a z => embed D (normalizeRows D v H a z)) H =
      fun a z => embed D (projectedRow D (normalizeRows D v H) H a z) := by
    funext a z
    by_cases hz : z ∈ H <;> simp [projectProfile, projectedRow, hz]
  rw [heq, l1_unit_group_iff _ (normalized_projected_L1 D v H)]
  constructor
  · intro h
    ext z
    exact (embedFun_injective D) (congrFun h z)
  · intro h
    simp only [h]

theorem normalized_feasible_iff (v : A → G → RootField D) (H : Finset G) (k : G → ℕ) :
    FeasibleEF (fun a z => embed D (normalizeRows D v H a z)) k ↔ FeasibleEF (fun a z => embed D (v a z)) k := by
  have hr : Represents (fun a z => embed D (v a z)) id (fun a z => embed D (normalizeRows D v H a z)) := by
    intro a
    refine ⟨embed D (rowScale D v H a), by simpa only [map_zero] using strictMono_embed D (rowScale_pos D v H a), fun z => ?_⟩
    change embed D (v a z) = embed D (rowScale D v H a) * embed D (normalizeRows D v H a z)
    rw [normalized_row_relation D v H a z, map_mul]
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨x, hx, fun a b => ?_⟩
    obtain ⟨c, hc, hutil⟩ := util_scaled hr a
    rw [hutil, hutil]
    exact mul_le_mul_of_nonneg_left (he a b) hc.le
  · rintro ⟨x, hx, he⟩
    refine ⟨x, hx, fun a b => ?_⟩
    obtain ⟨c, hc, hutil⟩ := util_scaled hr a
    have hh := he a b
    rw [hutil, hutil] at hh
    exact (mul_le_mul_iff_right₀ hc).mp hh

theorem normalized_localFeasible_iff [Nonempty A] (v : A → G → RootField D) (H : Finset G) (k : G → ℕ) :
    LocalSignedFeasible (fun a z => embed D (normalizeRows D v H a z)) H k ↔
      LocalSignedFeasible (fun a z => embed D (v a z)) H k := by
  rw [local_signed_test_iff_somewhere, local_signed_test_iff_somewhere]
  constructor <;> rintro ⟨k', hk', hout, hres⟩
  · exact ⟨k', (normalized_feasible_iff D v H k').mp hk', hout, hres⟩
  · exact ⟨k', (normalized_feasible_iff D v H k').mpr hk', hout, hres⟩

end EffectiveBasis
end FairInventories
