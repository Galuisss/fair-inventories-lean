import FairInventories.MixedExchange
import FairInventories.Unenvied

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

def CappedEnvy (v : A → G → ℝ) (x : A → G → ℕ) (B : ℝ) : Prop :=
  ∀ a b, util (v a) (x b) - util (v a) (x a) ≤ B

def PositiveOwners (v : A → G → ℝ) (x : A → G → ℕ) : Prop :=
  ∀ a z, 0 < x a z → 0 < v a z

noncomputable def trimAllocation (v : A → G → ℝ) (x : A → G → ℕ) : A → G → ℕ :=
  fun a z => if 0 < v a z then x a z else 0

omit [Fintype A] in
theorem trimAllocation_util {v : A → G → ℝ} (hv : ∀ a z, 0 ≤ v a z)
    (x : A → G → ℕ) (a : A) : util (v a) (trimAllocation v x a) = util (v a) (x a) := by
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : 0 < v a z
  · simp [trimAllocation, hz]
  · have hzero : v a z = 0 := le_antisymm (not_lt.mp hz) (hv a z)
    simp [hzero]

omit [Fintype A] [Fintype G] in
theorem trimAllocation_le (v : A → G → ℝ) (x : A → G → ℕ) : trimAllocation v x ≤ x := by
  intro a z
  dsimp [trimAllocation]
  split_ifs <;> omega

omit [Fintype A] [Fintype G] in
theorem trimAllocation_positive (v : A → G → ℝ) (x : A → G → ℕ) :
    PositiveOwners v (trimAllocation v x) := by
  intro a z hz
  by_contra h
  simp [trimAllocation, h] at hz

theorem permute_trim_capped {v : A → G → ℝ} {x : A → G → ℕ} {B : ℝ}
    (hv : ∀ a z, 0 ≤ v a z) (hcap : CappedEnvy v x B) (π : Equiv.Perm A)
    (hbetter : ∀ a, util (v a) (x a) ≤ util (v a) (x (π a))) :
    CappedEnvy v (trimAllocation v (fun a => x (π a))) B ∧
      (allocated (trimAllocation v (fun a => x (π a))) ≤ allocated x) ∧
      ∀ a, util (v a) (x a) ≤ util (v a) (trimAllocation v (fun a => x (π a)) a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    have ht := util_mono (hv a) (trimAllocation_le v (fun a => x (π a)) b)
    rw [trimAllocation_util hv]
    have hg := hcap a (π b)
    have hb := hbetter a
    linarith
  · intro z
    calc
      _ ≤ ∑ a, x (π a) z := Finset.sum_le_sum fun a _ => trimAllocation_le v (fun a => x (π a)) a z
      _ = allocated x z := by exact Equiv.sum_comp π (fun a => x a z)
  · intro a
    rw [trimAllocation_util hv]
    exact hbetter a

theorem add_small_good_to_unenvied {v : A → G → ℝ} {x : A → G → ℕ}
    (k : G → ℕ) (w : A) (g : G)
    (hv : ∀ a z, 0 ≤ v a z) (hvg : ∀ a, v a g ≤ 1)
    (hcap : CappedEnvy v x 1) (howners : PositiveOwners v x)
    (hstock : allocated x ≤ k) (hleft : allocated x g < k g) (hw : 0 < v w g)
    (hunenvied : ∀ a, 0 < v a g → util (v a) (x w) ≤ util (v a) (x a)) :
    ∃ y, allocated y ≤ k ∧ CappedEnvy v y 1 ∧ PositiveOwners v y ∧
      (∀ a, util (v a) (x a) ≤ util (v a) (y a)) ∧
      util (v w) (x w) < util (v w) (y w) := by
  classical
  let y : A → G → ℕ := fun a => if a = w then x a + Pi.single g 1 else x a
  have hutil (a b : A) : util (v a) (y b) = util (v a) (x b) + if b = w then v a g else 0 := by
    dsimp [y]
    split_ifs <;> simp [util_add, util_single]
  have hbetter (a : A) : util (v a) (x a) ≤ util (v a) (y a) := by
    rw [hutil]
    split_ifs
    · linarith [hv a g]
    · simp
  refine ⟨y, ?_, ?_, ?_, hbetter, ?_⟩
  · intro z
    have hs : allocated y z = allocated x z + if z = g then 1 else 0 := by
      have he (a : A) : y a z = x a z + if a = w ∧ z = g then 1 else 0 := by
        by_cases ha : a = w <;> by_cases hz : z = g <;> simp [y, ha, hz, Pi.single_apply]
      simp only [allocated, he, Finset.sum_add_distrib]
      by_cases hz : z = g <;> simp [hz]
    rw [hs]
    by_cases hz : z = g
    · subst z; simp; omega
    · simp [hz, hstock z]
  · intro a b
    rw [hutil, hutil]
    by_cases hb : b = w
    · subst b
      by_cases hpos : 0 < v a g
      · have hu := hunenvied a hpos
        have hp := hvg a
        split_ifs <;> linarith
      · have hz : v a g = 0 := le_antisymm (not_lt.mp hpos) (hv a g)
        simpa [hz] using hcap a w
    · have hgap := hcap a b
      simp only [ite_eq_right hb]
      split_ifs <;> linarith [hv a g]
  · intro a z hz
    by_cases ha : a = w
    · subst a
      by_cases hzg : z = g
      · simpa [hzg] using hw
      · apply howners w z
        simpa [y, hzg] using hz
    · apply howners a z
      simpa [y, ha] using hz
  · rw [hutil]
    simp only [ite_true]
    linarith

set_option maxHeartbeats 600000 in
/-- Unit-valued tail goods admit a positive-owner allocation whose envy gaps are
at most one. Goods ignored by everyone can remain for the final unenvied bundle. -/
theorem exists_small_goods_allocation (v : A → G → ℝ) (k : G → ℕ)
    (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1) :
    ∃ x, allocated x ≤ k ∧ CappedEnvy v x 1 ∧ PositiveOwners v x ∧
      ∀ z, (∃ a, 0 < v a z) → allocated x z = k z := by
  classical
  let S : Set (A → G → ℕ) := {x | allocated x ≤ k ∧ CappedEnvy v x 1 ∧ PositiveOwners v x}
  have hf : S.Finite := by
    refine (Set.finite_Iic (fun _a : A => k)).subset ?_
    intro x hx a z
    exact (Finset.single_le_sum (fun i _ => Nat.zero_le (x i z)) (Finset.mem_univ a)).trans (hx.1 z)
  have hn : hf.toFinset.Nonempty := by
    refine ⟨0, hf.mem_toFinset.mpr ?_⟩
    refine ⟨fun z => by simp [allocated], ?_, ?_⟩
    · intro a b; simp
    · intro a z hz; simp at hz
  let W (x : A → G → ℕ) := ∑ a, util (v a) (x a)
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image hf.toFinset W hn
  obtain ⟨hxstock, hxcap, hxowners⟩ := hf.mem_toFinset.mp hx
  refine ⟨x, hxstock, hxcap, hxowners, ?_⟩
  intro g hg
  by_contra hne
  have hleft : allocated x g < k g := lt_of_le_of_ne (hxstock g) hne
  let P := {a : A // 0 < v a g}
  obtain ⟨a, ha⟩ := hg
  letI : Nonempty P := ⟨⟨a, ha⟩⟩
  obtain ⟨σ, hown, j, hj⟩ :=
    unenvied_permutation (fun i j : P => util (v i.val) (x j.val))
  let π : Equiv.Perm A := Equiv.Perm.ofSubtype σ
  have hbetter (a : A) : util (v a) (x a) ≤ util (v a) (x (π a)) := by
    by_cases ha : 0 < v a g
    · have hπ : π a = (σ ⟨a, ha⟩).val := Equiv.Perm.ofSubtype_apply_of_mem σ ha
      rw [hπ]
      exact hown ⟨a, ha⟩
    · have hπ : π a = a := Equiv.Perm.ofSubtype_apply_of_not_mem σ ha
      rw [hπ]
  let y := trimAllocation v (fun a => x (π a))
  have ⟨hycap, hyle, hybetter⟩ := permute_trim_capped hv hxcap π hbetter
  have hys : allocated y ≤ k := hyle.trans hxstock
  have hyown : PositiveOwners v y := trimAllocation_positive v (fun a => x (π a))
  have hunenvied : ∀ a, 0 < v a g → util (v a) (y j.val) ≤ util (v a) (y a) := by
    intro a ha
    calc
      util (v a) (y j.val) ≤ util (v a) (x (π j.val)) :=
        util_mono (hv a) (trimAllocation_le v (fun a => x (π a)) j.val)
      _ ≤ util (v a) (x (π a)) := by
        have hπj : π j.val = (σ j).val := Equiv.Perm.ofSubtype_apply_of_mem σ j.property
        have hπa : π a = (σ ⟨a, ha⟩).val := Equiv.Perm.ofSubtype_apply_of_mem σ ha
        rw [hπj, hπa]
        exact hj ⟨a, ha⟩
      _ = util (v a) (y a) := (trimAllocation_util hv (fun a => x (π a)) a).symm
  have hyleft : allocated y g < k g := (hyle g).trans_lt hleft
  obtain ⟨z, hzstock, hzcap, hzowners, hzbetter, hzstrict⟩ :=
    add_small_good_to_unenvied k j.val g hv (fun a => hv1 a g) hycap hyown hys hyleft j.property hunenvied
  have hzmem : z ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨hzstock, hzcap, hzowners⟩
  have hW : W x < W z := by
    apply Finset.sum_lt_sum (fun a _ => (hybetter a).trans (hzbetter a))
    exact ⟨j.val, Finset.mem_univ _, (hybetter j.val).trans_lt hzstrict⟩
  exact hW.not_ge (hmax z hzmem)

end FairInventories
