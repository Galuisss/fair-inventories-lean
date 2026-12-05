import FairInventories.MixedSeed
import FairInventories.Unenvied

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

theorem MixedSeed.unenvied_zero {v u : A → G → ℝ} {x : A → G → ℕ} {b : ℕ}
    (hx : MixedSeed v u x b) (hzero : ∃ a, u a = 0) :
    ∃ π : Equiv.Perm A,
      (∀ a, u (π a) = u a) ∧ MixedSeed v u (fun a => x (π a)) b ∧
      (∀ a, util (v a) (x a) ≤ util (v a) (x (π a))) ∧
      (∀ z, allocated (fun a => x (π a)) z = allocated x z) ∧
      ∃ sink, u sink = 0 ∧ ∀ a, u a = 0 → util (v a) (x (π sink)) ≤ util (v a) (x (π a)) := by
  classical
  let Z := {a : A // u a = 0}
  obtain ⟨a₀, ha₀⟩ := hzero
  letI : Nonempty Z := ⟨⟨a₀, ha₀⟩⟩
  obtain ⟨σ, hown, sink, hsun⟩ := unenvied_permutation (fun a i : Z => util (v a.val) (x i.val))
  let π : Equiv.Perm A := Equiv.Perm.ofSubtype σ
  have hπ (a : A) (ha : u a = 0) : π a = (σ ⟨a, ha⟩).val := Equiv.Perm.ofSubtype_apply_of_mem σ ha
  have hπid (a : A) (ha : u a ≠ 0) : π a = a := Equiv.Perm.ofSubtype_apply_of_not_mem σ ha
  have hunit (a : A) : u (π a) = u a := by
    by_cases ha : u a = 0
    · rw [hπ a ha, (σ ⟨a, ha⟩).property, ha]
    · rw [hπid a ha]
  have hbetter (a : A) : util (v a) (x a) ≤ util (v a) (x (π a)) := by
    by_cases ha : u a = 0
    · rw [hπ a ha]
      exact hown ⟨a, ha⟩
    · rw [hπid a ha]
  have hnew : MixedSeed v u (fun a => x (π a)) b := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a i hai z hz
      have hclass : u a = u (π i) := hai.trans (hunit i).symm
      exact (hx.classEFX a (π i) hclass z hz).trans (hbetter a)
    · intro a i hai z hz
      have hclass : u a = u (π i) := hai.trans (hunit i).symm
      have hg := hx.classGap a (π i) hclass z hz
      have hb := hbetter a
      linarith
    · intro a ha i
      have hg := hx.activeGap a ha (π i)
      have hb := hbetter a
      linarith
    · intro a ha i hi
      have hne : u (π i) ≠ 0 := by simpa [hunit i] using hi
      exact (hx.zeroEF a ha (π i) hne).trans (hbetter a)
  refine ⟨π, hunit, hnew, hbetter, ?_, sink.val, sink.property, ?_⟩
  · intro z
    exact Equiv.sum_comp π (fun a => x a z)
  · intro a ha
    rw [hπ sink.val sink.property, hπ a ha]
    exact hsun ⟨a, ha⟩

end FairInventories
