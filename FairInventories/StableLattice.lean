import FairInventories.Basic

namespace FairInventories
namespace StableEF

open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {A G I : Type*} [Fintype A] [Fintype G] [Fintype I]

/-- Utility on signed integer bundles. -/
def intUtil (w : G → ℝ) (u : G → ℤ) : ℝ := ∑ z, w z * u z

@[simp] theorem intUtil_zero (w : G → ℝ) : intUtil w 0 = 0 := by simp [intUtil]

theorem intUtil_add (w : G → ℝ) (u u' : G → ℤ) :
    intUtil w (u + u') = intUtil w u + intUtil w u' := by
  simp [intUtil, mul_add, Finset.sum_add_distrib]

theorem intUtil_sub (w : G → ℝ) (u u' : G → ℤ) :
    intUtil w (u - u') = intUtil w u - intUtil w u' := by
  simp [intUtil, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem intUtil_natCast (w : G → ℝ) (u : G → ℕ) :
    intUtil w (fun z => (u z : ℤ)) = util w u := by simp [intUtil, util]

/-- Integer trades of zero utility. -/
def indifference (w : G → ℝ) : AddSubgroup (G → ℤ) where
  carrier := {u | intUtil w u = 0}
  zero_mem' := intUtil_zero w
  add_mem' := by intro a b ha hb; simp_all [intUtil_add]
  neg_mem' := by intro a ha; simpa [intUtil, Finset.sum_neg_distrib] using congrArg Neg.neg ha

/-- Coordinatewise multiples of a fixed integer. -/
def multiples (g : ℕ) : AddSubgroup (G → ℤ) where
  carrier := {u | ∀ z, (g : ℤ) ∣ u z}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb z; exact dvd_add (ha z) (hb z)
  neg_mem' := by intro a ha z; exact dvd_neg.mpr (ha z)

noncomputable def groupSize (f : A → I) (i : I) : ℕ := by
  classical
  exact (Finset.univ.filter fun a => f a = i).card

noncomputable def groupGcd (f : A → I) : ℕ := Finset.univ.gcd (groupSize f)

 theorem groupGcd_dvd (f : A → I) (i : I) : groupGcd f ∣ groupSize f i :=
  Finset.gcd_dvd (Finset.mem_univ i)

/-- The stable inventory lattice, expressed without a choice of lattice bases. -/
noncomputable def inventoryLattice (f : A → I) (w : I → G → ℝ) : AddSubgroup (G → ℤ) :=
  multiples (groupGcd f) ⊔ ⨆ i, indifference (w i)

/-- The rows of one valuation group differ by positive scale factors. -/
def Represents (v : A → G → ℝ) (f : A → I) (w : I → G → ℝ) : Prop :=
  ∀ a, ∃ c : ℝ, 0 < c ∧ ∀ z, v a z = c * w (f a) z

theorem util_scaled {v : A → G → ℝ} {f : A → I} {w : I → G → ℝ}
    (h : Represents v f w) (a : A) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : G → ℕ, util (v a) b = c * util (w (f a)) b := by
  obtain ⟨c, hc, he⟩ := h a
  refine ⟨c, hc, fun b => ?_⟩
  simp only [util, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem ef_same_group_equal {v : A → G → ℝ} {f : A → I} {w : I → G → ℝ}
    (h : Represents v f w) {x : A → G → ℕ} (hx : EF v x)
    {a b : A} (hab : f a = f b) : util (w (f a)) (x a) = util (w (f a)) (x b) := by
  obtain ⟨c, hc, he⟩ := util_scaled h a
  obtain ⟨c', hc', he'⟩ := util_scaled h b
  have h₁ := hx a b
  have h₂ := hx b a
  rw [he, he] at h₁
  rw [he', he', ← hab] at h₂
  exact le_antisymm ((mul_le_mul_iff_right₀ hc').mp h₂) ((mul_le_mul_iff_right₀ hc).mp h₁)

theorem group_sum_mem_lattice {v : A → G → ℝ} {f : A → I} {w : I → G → ℝ}
    (hr : Represents v f w) {x : A → G → ℕ} (he : EF v x) (i : I) :
    (fun z => ∑ a ∈ Finset.univ.filter (fun a => f a = i), (x a z : ℤ)) ∈
      inventoryLattice f w := by
  classical
  let s : Finset A := Finset.univ.filter fun a => f a = i
  by_cases hs : s.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hs
    have ha₀i : f a₀ = i := (Finset.mem_filter.mp ha₀).2
    let r : G → ℤ := fun z => (s.card : ℤ) * (x a₀ z : ℤ)
    let u : G → ℤ := fun z => ∑ a ∈ s, ((x a z : ℤ) - (x a₀ z : ℤ))
    have hrmem : r ∈ multiples (groupGcd f) := by
      intro z
      exact dvd_mul_of_dvd_left (by exact_mod_cast groupGcd_dvd f i) _
    have humem : u ∈ indifference (w i) := by
      change intUtil (w i) u = 0
      simp only [intUtil, u, Finset.mul_sum, Int.cast_sum, Int.cast_sub, mul_sub]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro a ha
      have hai : f a = i := (Finset.mem_filter.mp ha).2
      have hu := ef_same_group_equal hr he (a := a) (b := a₀) (hai.trans ha₀i.symm)
      simpa [hai, util, ← Finset.sum_sub_distrib] using sub_eq_zero.mpr hu
    have heq : (fun z => ∑ a ∈ s, (x a z : ℤ)) = r + u := by
      ext z
      simp [r, u, Finset.sum_sub_distrib, nsmul_eq_mul]
    rw [heq]
    exact (inventoryLattice f w).add_mem
      (AddSubgroup.mem_sup_left hrmem)
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_iSup_of_mem i humem))
  · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [show (Finset.univ.filter fun a => f a = i) = s from rfl, hs', Finset.sum_empty]
    exact (inventoryLattice f w).zero_mem

/-- Complete envy-free allocations satisfy every stable inventory congruence. -/
theorem feasible_mem_inventoryLattice {v : A → G → ℝ} {f : A → I} {w : I → G → ℝ}
    (hr : Represents v f w) {k : G → ℕ} (hk : FeasibleEF v k) :
    (fun z => (k z : ℤ)) ∈ inventoryLattice f w := by
  classical
  obtain ⟨x, hc, he⟩ := hk
  have hmem := (inventoryLattice f w).sum_mem
    (t := Finset.univ) (fun i _ => group_sum_mem_lattice hr he i)
  convert hmem using 1
  ext z
  simp only [Finset.sum_apply]
  rw [Finset.sum_fiberwise Finset.univ f (fun a => (x a z : ℤ))]
  exact_mod_cast (hc z).symm

end StableEF
end FairInventories
