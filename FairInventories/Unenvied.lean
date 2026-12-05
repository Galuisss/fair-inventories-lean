import FairInventories.Basic

namespace FairInventories

variable {A : Type*} [Fintype A] [Nonempty A]

private theorem periodic_nonempty (f : A → A) : (Function.periodicPts f).Nonempty := by
  classical
  let x : A := Classical.arbitrary A
  obtain ⟨m,n,heq,hne⟩ : ∃ m n : ℕ, f^[m] x = f^[n] x ∧ m ≠ n := by
    simpa [Function.Injective] using not_injective_infinite_finite (f^[·] x)
  wlog hmn : m < n generalizing m n
  · exact this n m heq.symm hne.symm (by omega)
  refine ⟨f^[m] x,n-m,by omega,?_⟩
  change f^[n-m] (f^[m] x) = f^[m] x
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn.le,heq]

/-- Rotate bundles so that every own utility weakly improves and some bundle
is weakly worse than every observer's own bundle. -/
theorem unenvied_permutation (V : A → A → ℝ) :
    ∃ σ : Equiv.Perm A, (∀ i, V i i ≤ V i (σ i)) ∧
      ∃ j, ∀ i, V i (σ j) ≤ V i (σ i) := by
  classical
  let admissible := Finset.univ.filter fun σ : Equiv.Perm A => ∀ i, V i i ≤ V i (σ i)
  have nonempty : admissible.Nonempty := ⟨Equiv.refl _, by simp [admissible]⟩
  obtain ⟨σ,hσ,hmax⟩ := Finset.exists_max_image admissible (fun σ => ∑ i, V i (σ i)) nonempty
  have hown := (Finset.mem_filter.mp hσ).2
  refine ⟨σ,hown,?_⟩
  by_contra! hn
  choose f hf using hn
  let S := Function.periodicPts f
  let π : Equiv.Perm S := Set.BijOn.equiv f (Function.bijOn_periodicPts f)
  let τ := Equiv.Perm.ofSubtype π
  have hτ (j : A) : τ j = if j ∈ S then f j else j := by
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj]; exact Equiv.Perm.ofSubtype_apply_of_mem π hj
    · rw [ite_eq_right hj]; exact Equiv.Perm.ofSubtype_apply_of_not_mem π hj
  let σ' := τ.symm.trans σ
  have move (i : A) : V i (σ i) ≤ V i (σ' i) := by
    obtain ⟨j,rfl⟩ := τ.surjective i
    change V (τ j) (σ (τ j)) ≤ V (τ j) (σ (τ.symm (τ j)))
    rw [τ.symm_apply_apply,hτ]
    by_cases h : j ∈ S <;> simp [h,(hf j).le]
  have admiss : σ' ∈ admissible := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun i => (hown i).trans (move i)⟩
  obtain ⟨j,hj⟩ := periodic_nonempty f
  have strict : V (τ j) (σ (τ j)) < V (τ j) (σ' (τ j)) := by
    change _ < V (τ j) (σ (τ.symm (τ j)))
    rw [τ.symm_apply_apply,hτ,ite_eq_left (show j ∈ S from hj)]
    exact hf j
  exact (not_lt_of_ge (hmax _ admiss)) (Finset.sum_lt_sum (fun i _ => move i) ⟨_,Finset.mem_univ _,strict⟩)

theorem exists_unenvied_efx {G : Type*} [Fintype G] {v : A → G → ℝ} {k : G → ℕ}
    (h : FeasibleEFX v k) :
    ∃ x, Complete x k ∧ EFX v x ∧ ∃ j, ∀ i, util (v i) (x j) ≤ util (v i) (x i) := by
  obtain ⟨x,hk,he⟩ := h
  obtain ⟨σ,hown,j,hj⟩ := unenvied_permutation (fun i a => util (v i) (x a))
  refine ⟨fun a => x (σ a),?_,?_,j,hj⟩
  · intro z; exact (Equiv.sum_comp σ fun a => x a z).trans (hk z)
  · intro i b z hz; exact (he i (σ b) z hz).trans (hown i)

end FairInventories
