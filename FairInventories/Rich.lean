import FairInventories.Basic

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

theorem feasibleEF_add {v : A → G → ℝ} {k l : G → ℕ}
    (hk : FeasibleEF v k) (hl : FeasibleEF v l) : FeasibleEF v (k + l) := by
  obtain ⟨x, hx, ex⟩ := hk
  obtain ⟨y, hy, ey⟩ := hl
  refine ⟨fun a => x a + y a, ?_, ?_⟩
  · intro z; simp [Finset.sum_add_distrib, hx z, hy z]
  · intro a b; simpa only [util_add] using add_le_add (ex a b) (ey a b)

theorem feasibleEF_nsmul {v : A → G → ℝ} {k : G → ℕ}
    (hk : FeasibleEF v k) (m : ℕ) : FeasibleEF v (m • k) := by
  induction m with
  | zero => simpa using feasibleEF_zero v
  | succ m ih => simpa only [succ_nsmul] using feasibleEF_add ih hk

theorem feasibleEF_sum {I : Type*} (s : Finset I) (v : A → G → ℝ) (k : I → G → ℕ)
    (hk : ∀ i ∈ s, FeasibleEF v (k i)) : FeasibleEF v (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using feasibleEF_zero v
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact feasibleEF_add (hk i (by simp)) (ih fun j hj => hk j (by simp [hj]))

/-- Sufficiency on pure stocks and compensation of each single outside good imply
sufficiency uniformly over all outside stocks. -/
theorem sufficientEF_iff_single_items [Nonempty A] [DecidableEq G] (v : A → G → ℝ) (H : Set G) :
    Sufficient (FeasibleEF v) H ↔
      (∃ M : ℕ, ∀ k, (∀ z ∈ H, M ≤ k z) → (∀ z ∉ H, k z = 0) → FeasibleEF v k) ∧
      (∀ z ∉ H, ∃ c, FeasibleEF v c ∧
        ∀ j ∉ H, c j = if j = z then 1 else 0) := by
  classical
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨⟨M, fun k hk _ => hM k hk⟩, ?_⟩
    intro z hz
    let c (j : G) : ℕ := if j ∈ H then M else if j = z then 1 else 0
    exact ⟨c, hM c (by intro j hj; simp [c, hj]), by intro j hj; simp [c, hj]⟩
  · rintro ⟨⟨M, hM⟩, one⟩
    have items : ∀ z, ∃ c, FeasibleEF v c ∧
        (z ∉ H → ∀ j ∉ H, c j = if j = z then 1 else 0) := by
      intro z; by_cases h : z ∈ H
      · exact ⟨0, feasibleEF_zero v, fun hn => False.elim (hn h)⟩
      · obtain ⟨c, hc, hp⟩ := one z h
        exact ⟨c, hc, fun _ => hp⟩
    choose C hC hord using items
    let n := Fintype.card A
    let B := ∑ i, ∑ j, n * C i j
    refine ⟨M + B, ?_⟩
    intro k hk
    let tail (j : G) := if j ∈ H then 0 else k j % n
    let round (j : G) := if j ∈ H then 0 else k j / n
    let spent : G → ℕ := ∑ i, tail i • C i
    have hs : FeasibleEF v spent := feasibleEF_sum _ _ _ (fun i _ => feasibleEF_nsmul (hC i) _)
    have spent_apply (j : G) : spent j = ∑ i, tail i * C i j := by simp [spent, Finset.sum_apply]
    have hb (j : G) : spent j ≤ B := by
      rw [spent_apply]
      apply Finset.sum_le_sum
      intro i _
      apply le_trans _ (Finset.single_le_sum (f := fun j => n * C i j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      apply Nat.mul_le_mul_right
      dsimp [tail]
      split_ifs <;> first | omega | exact (Nat.mod_lt _ Fintype.card_pos).le
    have ho (j : G) (hj : j ∉ H) : spent j = tail j := by
      rw [spent_apply, Finset.sum_eq_single j]
      · simp [hord j hj j hj]
      · intro i _ hij
        by_cases hi : i ∈ H
        · simp [tail, hi]
        · simp [hord i hi j hj, Ne.symm hij]
      · simp
    let pure (j : G) := if j ∈ H then k j - spent j else 0
    have hp : FeasibleEF v pure := hM pure (by
      intro j hj; simp only [pure, ite_eq_left hj]; have := hk j hj; have := hb j; omega)
      (by intro j hj; simp [pure, hj])
    have eqk : (fun z => (pure + spent) z + n * round z) = k := by
      funext z
      by_cases hz : z ∈ H
      · simp only [Pi.add_apply, pure, round, ite_eq_left hz, Nat.mul_zero, Nat.add_zero]
        have := hk z hz; have := hb z; omega
      · simpa [pure, round, tail, hz, ho z hz] using Nat.mod_add_div (k z) n
    rw [← eqk]
    exact feasibleEF_rounds v (feasibleEF_add hp hs) round

end FairInventories
