import FairInventories.SignedSlice

namespace FairInventories

open StableEF

variable {A G : Type*} [Fintype A] [Fintype G]

private theorem signed_price_upper (v p : G → ℝ) (J : Set G) (x : G → ℤ)
    (hJ : ∀ z ∈ J, v z = p z) (hv : ∀ z, v z ≤ p z) (hn : ∀ z ∉ J, 0 ≤ x z) :
    intUtil v x ≤ intUtil p x := by
  apply Finset.sum_le_sum; intro z _
  by_cases hz : z ∈ J
  · rw [hJ _ hz]
  · exact mul_le_mul_of_nonneg_right (hv _) (by exact_mod_cast hn _ hz)

/-- Winning bids price the outside items. A signed common-price trade on J
preserves the upper bound on every observer's value of a deleted bundle. -/
theorem signedRobust_of_prices (v : A → G → ℝ) (p : G → ℝ) (J : Set G) (x : A → G → ℤ)
    (hJ : ∀ a z, z ∈ J → v a z = p z) (hv : ∀ a z, v a z ≤ p z)
    (hn : ∀ a z, z ∉ J → 0 ≤ x a z)
    (hown : ∀ a z, z ∉ J → 0 < x a z → v a z = p z)
    (hgap : ∀ a b z, intUtil p (x b) - intUtil p (x a) ≤ p z) :
    SignedRobust v J x := by
  classical
  have own (i) : intUtil (v i) (x i) = intUtil p (x i) := by
    apply Finset.sum_congr rfl; intro z _
    by_cases hz : z ∈ J
    · rw [hJ i z hz]
    by_cases hpos : 0 < x i z
    · rw [hown i z hz hpos]
    · simp [le_antisymm (not_lt.mp hpos) (hn i z hz)]
  intro a b z hz
  let unit (j : G) : ℤ := if j = z then 1 else 0
  have hu (w : G → ℝ) : intUtil w unit = w z := by simp [unit,intUtil,mul_ite]
  have hup := signed_price_upper (v a) p J (x b - unit) (hJ a) (hv a) (by
    intro j hj
    by_cases he : j = z
    · subst j; have hx := hz.resolve_right hj; simp [unit]; omega
    · simpa [unit,he] using hn b j hj)
  rw [intUtil_sub,intUtil_sub,hu,hu] at hup
  rw [own]; linarith [hgap a b z]

/-- The common prices on J admit arbitrarily accurate integer payments. -/
def DenseTrades (p : G → ℝ) (J : Set G) : Prop :=
  ∀ (u : ℝ) (ε : ℝ), 0 < ε → ∃ l : G → ℤ, (∀ z ∉ J, l z = 0) ∧ |intUtil p l - u| < ε

theorem dense_price_certificates [Nonempty A] [Nonempty G] (v : A → G → ℝ) (J : Set G)
    (F : G → ℕ) (p : G → ℝ) (hp : ∀ z, 0 < p z)
    (hJ : ∀ i z, z ∈ J → v i z = p z) (hv : ∀ i z, v i z ≤ p z)
    (winning : ∀ z, ∃ i, v i z = p z) (dense : DenseTrades p J) :
    ∀ r : G → Fin (Fintype.card A), ∃ x, SignedCertificate v J F r x := by
  classical
  choose winner hw using winning
  obtain ⟨h,_,hmin⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  let n : ℕ := Fintype.card A
  have hnr : 0 < (n : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  let a₀ : A := Classical.arbitrary A
  intro r
  let base (i : A) (z : G) : ℤ :=
    if z ∈ J then (if i = a₀ then (r z : ℕ) else 0) else (if i = winner z then F z else 0)
  let ε := p h / (3 * n)
  have heps : 0 < ε := div_pos (hp h) (by positivity)
  choose l hs he using fun i => dense (-(intUtil p (base i)) / n) ε heps
  let x (i : A) (z : G) := base i z + (n : ℤ) * l i z
  have hx (i) : intUtil p (x i) = intUtil p (base i) + (n : ℝ) * intUtil p (l i) := by
    simp [x,intUtil,Int.cast_add,Int.cast_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_add,mul_left_comm]
  have bound (i) : |intUtil p (x i)| < p h / 3 := by
    have hh := mul_lt_mul_of_pos_left (he i) hnr
    have hmul (a : ℝ) : (n : ℝ) * |a| = |(n : ℝ) * a| := by rw [abs_mul,abs_of_pos hnr]
    rw [hmul] at hh
    rw [hx]
    convert hh using 1
    · congr 1; field_simp; ring
    · dsimp [ε]; field_simp
  have hoff (i z) (hz : z ∉ J) : x i z = if i = winner z then (F z : ℤ) else 0 := by
    simp [x,base,hz,hs _ _ hz]
  have hnon (i : A) (z : G) (hz : z ∉ J) : 0 ≤ x i z := by rw [hoff i z hz]; split_ifs <;> positivity
  refine ⟨x, signedRobust_of_prices v p J x hJ hv hnon ?_ ?_,hnon,?_,?_⟩
  · intro i z hz h
    rw [hoff i z hz] at h
    split_ifs at h with he
    · simpa [he] using hw z
    · omega
  · intro i j z
    have h₁ := (abs_lt.mp (bound i)).1
    have h₂ := (abs_lt.mp (bound j)).2
    linarith [hmin z (Finset.mem_univ _), hp h]
  · intro z hz
    have hsum : (∑ i, x i z) = (r z : ℕ) + (n : ℤ) * ∑ i, l i z := by
      simp [x,base,hz,Finset.sum_add_distrib,Finset.mul_sum]
    rw [hsum]
    exact Int.modEq_iff_dvd.mpr ⟨-∑ i, l i z,by change _ = (n : ℤ) * _; ring⟩
  · intro z hz; simp [hoff _ _ hz]

theorem dense_price_slice [Nonempty A] [Nonempty G] (v : A → G → ℝ) (J : Set G)
    (F : G → ℕ) (p : G → ℝ) (hp : ∀ z, 0 < p z)
    (hJ : ∀ i z, z ∈ J → v i z = p z) (hv : ∀ i z, v i z ≤ p z)
    (winning : ∀ z, ∃ i, v i z = p z) (dense : DenseTrades p J) :
    ∃ M : ℕ, ∀ k, (∀ z ∈ J, M ≤ k z) → (∀ z ∉ J, k z = F z) → FeasibleEFX v k :=
  eventual_efx_of_signed v J F (dense_price_certificates v J F p hp hJ hv winning dense)

end FairInventories
