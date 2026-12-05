import FairInventories.MixedExchange

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

/-- The final coin payment converts the two populations' local EFX allocations
and bounded cross-population envy into complete EFX, including a zero-valued tail. -/
theorem mixed_final_coin_settlement [DecidableEq G] (v : A → G → ℝ) (x : A → G → ℕ)
    (k : G → ℕ) (c : G) (w : A) (Q r tail : ℕ)
    (hv : ∀ a z, 0 ≤ v a z) (hw : v w c = 0) (htail : tail ≤ r)
    (hcomplete : Complete x k)
    (hP : EFXWithin v x {a | 0 < v a c})
    (hZ : EFXWithin v x {a | v a c = 0})
    (hgap : ∀ a, 0 < v a c → ∀ b, 0 < v b c →
      util (v a) (x b) - util (v a) (x a) ≤ v a c)
    (hZP : ∀ a, v a c = 0 → ∀ b, 0 < v b c → util (v a) (x b) ≤ util (v a) (x a))
    (hPZ : ∀ a, 0 < v a c → ∀ b, v b c = 0 →
      util (v a) (x b) - util (v a) (x a) ≤ v a c * Q)
    (hunenvied : ∀ a, v a c = 0 → util (v a) (x w) ≤ util (v a) (x a)) :
    FeasibleEFX v (fun z => k z + if z = c then
      Fintype.card {a : A // 0 < v a c} * (Q + r) + tail else 0) := by
  classical
  let d : A → ℕ := fun a => if 0 < v a c then Q + r else if a = w then tail else 0
  let y : A → G → ℕ := fun a => x a + Pi.single c (d a)
  have hPpay (a : A) (ha : 0 < v a c) : d a = Q + r := by simp [d, ha]
  have hZpay (a : A) (ha : v a c = 0) : d a = if a = w then tail else 0 := by simp [d, ha]
  have hutil (a b : A) : util (v a) (y b) = util (v a) (x b) + v a c * d b := by
    simp [y, util_add, util_single]
  have hnew (b : A) (z : G) (hz : 0 < y b z) (hx : ¬ 0 < x b z) : z = c ∧ 0 < d b := by
    by_cases hzc : z = c
    · subst z
      refine ⟨rfl, ?_⟩
      simp [y] at hz
      omega
    · have : y b z = x b z := by simp [y, Pi.single_apply, hzc]
      rw [this] at hz
      exact (hx hz).elim
  have heP : EFXWithin v y {a | 0 < v a c} := by
    intro a ha b hb z hz
    change 0 < v a c at ha
    change 0 < v b c at hb
    rw [hutil, hutil, hPpay a ha, hPpay b hb]
    by_cases hx : 0 < x b z
    · have h := hP a ha b hb z hx
      linarith
    · obtain ⟨rfl, _⟩ := hnew b z hz hx
      have h := hgap a ha b hb
      linarith
  have heZ : EFXWithin v y {a | v a c = 0} := by
    intro a ha b hb z hz
    change v a c = 0 at ha
    change v b c = 0 at hb
    rw [hutil, hutil, ha, zero_mul, zero_mul, add_zero, add_zero]
    by_cases hx : 0 < x b z
    · exact hZ a ha b hb z hx
    · obtain ⟨rfl, hd⟩ := hnew b z hz hx
      rw [hZpay b hb] at hd
      have hbw : b = w := by split_ifs at hd with hbw; exact hbw; omega
      rw [ha, sub_zero, hbw]
      exact hunenvied a ha
  have hcrossP : ∀ a, 0 < v a c → ∀ b, v b c = 0 → util (v a) (y b) ≤ util (v a) (y a) := by
    intro a ha b hb
    rw [hutil, hutil, hPpay a ha]
    have hbase := hPZ a ha b hb
    have hpay : d b ≤ r := by rw [hZpay b hb]; split_ifs <;> omega
    have hmul := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpay) (hv a c)
    push_cast
    nlinarith
  have hcrossZ : ∀ a, v a c = 0 → ∀ b, 0 < v b c → util (v a) (y b) ≤ util (v a) (y a) := by
    intro a ha b hb
    simpa [hutil, ha] using hZP a ha b hb
  have hcover : ∀ a, a ∈ {a | 0 < v a c} ∨ a ∈ {a | v a c = 0} := by
    intro a
    rcases (hv a c).eq_or_lt with h | h
    · exact Or.inr h.symm
    · exact Or.inl h
  have hfair : EFX v y := efx_of_partition hv hcover heP heZ hcrossP hcrossZ
  have hdsum : ∑ a, d a = Fintype.card {a : A // 0 < v a c} * (Q + r) + tail := by
    have heq (a : A) : d a = (if 0 < v a c then Q + r else 0) + (if a = w then tail else 0) := by
      by_cases ha : 0 < v a c
      · have hne : a ≠ w := by intro he; subst a; simpa [hw] using ha
        simp [d, ha, hne]
      · simp [d, ha]
    simp_rw [heq]
    rw [Finset.sum_add_distrib]
    simp [Fintype.card_subtype, Finset.sum_ite, Finset.sum_const]
  refine ⟨y, ?_, hfair⟩
  intro z
  simp only [y, Pi.add_apply, Finset.sum_add_distrib, hcomplete z]
  by_cases hzc : z = c
  · subst z
    simpa [hdsum]
  · simp [Pi.single_apply, hzc]

end FairInventories
