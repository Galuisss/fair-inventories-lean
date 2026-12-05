import FairInventories.StableGroups
import FairInventories.Basis

namespace FairInventories
namespace StableEF

open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {A G I : Type*} [Fintype A] [Fintype G] [Fintype I]

/-- Directed word length in the inventory quotient, using one physical item as a step. -/
noncomputable def residueDistance (L : AddSubgroup (G → ℤ)) (k : G → ℕ) : ℕ :=
  sInf {d | ∃ a : G → ℕ, (fun z => (k z : ℤ) - a z) ∈ L ∧ d = ∑ z, a z}

theorem residueDistance_minimizer (L : AddSubgroup (G → ℤ)) (k : G → ℕ) :
    ∃ a : G → ℕ, (fun z => (k z : ℤ) - a z) ∈ L ∧ residueDistance L k = ∑ z, a z := by
  let S : Set ℕ := {d | ∃ a : G → ℕ, (fun z => (k z : ℤ) - a z) ∈ L ∧ d = ∑ z, a z}
  have hs : S.Nonempty := ⟨∑ z, k z, k, by convert L.zero_mem using 1; ext z; simp, rfl⟩
  exact Nat.sInf_mem hs

/-- A shortest nonnegative representative uses fewer than one period in each coordinate. -/
theorem shortest_representative_bounded (L : AddSubgroup (G → ℤ)) (k a : G → ℕ)
    (ha : (fun z => (k z : ℤ) - a z) ∈ L) (hmin : residueDistance L k = ∑ z, a z)
    (q : G → ℕ) (hq : ∀ z, 0 < q z) (hstep : ∀ z, Pi.single z (q z : ℤ) ∈ L) :
    ∀ z, a z < q z := by
  classical
  intro z
  by_contra hn
  have hle : q z ≤ a z := Nat.le_of_not_gt hn
  let b := Function.update a z (a z - q z)
  have hab : (fun t => (a t : ℤ) - b t) = Pi.single z (q z : ℤ) := by
    ext t
    by_cases ht : t = z
    · subst t
      simp only [b, Function.update_self, Nat.cast_sub hle, Pi.single_eq_same]
      ring
    · simp [b, Function.update_of_ne ht, Pi.single_apply, ht]
  have hbmem : (fun t => (k t : ℤ) - b t) ∈ L := by
    have hs := L.add_mem ha (hstep z)
    rw [← hab] at hs
    convert hs using 1
    ext t
    simp only [Pi.add_apply]
    ring
  have hblt : (∑ t, b t) < ∑ t, a t := by
    apply Finset.sum_lt_sum
    · intro t _
      by_cases ht : t = z
      · subst t; simpa [b] using Nat.sub_le (a z) (q z)
      · simp [b, ht]
    · refine ⟨z, Finset.mem_univ _, ?_⟩
      simpa [b] using Nat.sub_lt ((hq z).trans_le hle) (hq z)
  have hsmall : residueDistance L k ≤ ∑ t, b t := Nat.sInf_le ⟨b, hbmem, rfl⟩
  rw [hmin] at hsmall
  omega

/-- The disposal formula at coordinatewise period-dependent depth. -/
theorem minimumDiscard_eq_residueDistance_of_stable (v : A → G → ℝ)
    (L : AddSubgroup (G → ℤ)) (M : ℕ)
    (hnecessary : ∀ k, FeasibleEF v k → (fun z => (k z : ℤ)) ∈ L)
    (hstable : ∀ k, (∀ z, M ≤ k z) → (fun z => (k z : ℤ)) ∈ L → FeasibleEF v k)
    (q : G → ℕ) (hq : ∀ z, 0 < q z) (hstep : ∀ z, Pi.single z (q z : ℤ) ∈ L)
    (k : G → ℕ) (hk : ∀ z, M + q z - 1 ≤ k z) :
    minimumDiscard v k = residueDistance L k := by
  classical
  obtain ⟨a, ha, ham⟩ := residueDistance_minimizer L k
  have hab := shortest_representative_bounded L k a ha ham q hq hstep
  have hal : ∀ z, a z ≤ k z := by intro z; have := hk z; have := hab z; omega
  have hdepth : ∀ z, M ≤ k z - a z := by intro z; have := hk z; have := hab z; omega
  have hf : FeasibleEF v (fun z => k z - a z) := hstable _ hdepth (by
    simpa only [Nat.cast_sub (hal _)] using ha)
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨fun z => k z - a z, fun z => Nat.sub_le _ _, hf, ?_⟩
    rw [ham]
    apply Finset.sum_congr rfl
    intro z _
    exact (Nat.sub_sub_self (hal z)).symm
  · apply le_csInf
    · exact ⟨∑ z, k z, 0, fun z => Nat.zero_le _, feasibleEF_zero v, by simp⟩
    · rintro d ⟨l, hl, hf, rfl⟩
      apply Nat.sInf_le
      refine ⟨fun z => k z - l z, ?_, rfl⟩
      convert hnecessary l hf using 1
      ext z
      simp only [Nat.cast_sub (hl z)]
      ring

noncomputable def coordinatePeriod (L : AddSubgroup (G → ℤ)) (z : G) : ℕ := by
  classical
  exact addOrderOf ((QuotientAddGroup.mk' L) (Pi.single z 1))

theorem coordinatePeriod_mem (L : AddSubgroup (G → ℤ)) (z : G) :
    Pi.single z (coordinatePeriod L z : ℤ) ∈ L := by
  classical
  have hz := addOrderOf_nsmul_eq_zero ((QuotientAddGroup.mk' L) (Pi.single z 1))
  have hm : coordinatePeriod L z • Pi.single z (1 : ℤ) ∈ L := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change (QuotientAddGroup.mk' L) (coordinatePeriod L z • Pi.single z (1 : ℤ)) = 0
    rw [map_nsmul]
    exact hz
  convert hm using 1
  ext t
  simp only [Pi.single_apply, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> simp

theorem coordinatePeriod_pos_dvd (L : AddSubgroup (G → ℤ)) (g : ℕ) (hg : 0 < g)
    (hL : multiples (G := G) g ≤ L) (z : G) :
    0 < coordinatePeriod L z ∧ coordinatePeriod L z ∣ g := by
  classical
  have hm : g • Pi.single z (1 : ℤ) ∈ L := by
    apply hL
    intro t
    simp only [Pi.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _
  have hz : g • (QuotientAddGroup.mk' L) (Pi.single z 1) = 0 := by
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hm
  exact ⟨(isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨g, hg, hz⟩).addOrderOf_pos,
    addOrderOf_dvd_of_nsmul_eq_zero hz⟩

/-- Theorem 1.3, including the exact stable minimum-disposal formula. -/
theorem stable_inventory_and_disposal (v : A → G → ℝ) [Nonempty A] :
    let f := valuationGroupOf v
    let w := valuationGroupRow v
    let L := inventoryLattice f w
    ∃ M : ℕ,
      (∀ k : G → ℕ, (∀ z, M ≤ k z) →
        (FeasibleEF v k ↔ (fun z => (k z : ℤ)) ∈ L)) ∧
      (∀ k : G → ℕ, (∀ z, M + coordinatePeriod L z - 1 ≤ k z) →
        minimumDiscard v k = residueDistance L k) ∧
      (∀ k : G → ℕ, (∀ z, M + groupGcd f - 1 ≤ k z) →
        minimumDiscard v k = residueDistance L k) := by
  classical
  dsimp only
  let f := valuationGroupOf v
  let w := valuationGroupRow v
  let L := inventoryLattice f w
  obtain ⟨M, hM⟩ := stable_inventory_lattice v
  have hg : 0 < groupGcd f := groupGcd_pos f
  have hL : multiples (G := G) (groupGcd f) ≤ L := le_sup_left
  have hp := coordinatePeriod_pos_dvd L (groupGcd f) hg hL
  have hformula : ∀ k : G → ℕ, (∀ z, M + coordinatePeriod L z - 1 ≤ k z) →
      minimumDiscard v k = residueDistance L k := by
    intro k hk
    exact minimumDiscard_eq_residueDistance_of_stable v L M
      (fun _ => feasible_mem_inventoryLattice (valuationGroup_represents v))
      (fun k hk hmem => (hM k hk).mpr hmem)
      (coordinatePeriod L) (fun z => (hp z).1) (coordinatePeriod_mem L) k hk
  refine ⟨M, hM, hformula, fun k hk => hformula k (fun z => ?_)⟩
  exact (Nat.sub_le_sub_right (Nat.add_le_add_left (Nat.le_of_dvd hg (hp z).2) M) 1).trans (hk z)

end StableEF
end FairInventories
