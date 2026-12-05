import FairInventories.Basic

namespace FairInventories

namespace UnitCoin

variable {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]

def stock (F : G → ℕ) (c : G) (K : ℕ) : G → ℕ :=
  Function.update F c K

theorem util_parts (v : G → ℝ) (x : G → ℕ) (c : G) :
    util v x = v c * x c + ∑ z ∈ Finset.univ.erase c, v z * x z := by
  rw [add_comm]; exact (Finset.sum_erase_add _ _ (Finset.mem_univ c)).symm

theorem coin_range {v : A → G → ℝ} {F : G → ℕ} {c : G} {K : ℕ} {x : A → G → ℕ}
    (h : Complete x (stock F c K)) (he : EFX v x) (hv : ∀ i z, 0 ≤ v i z)
    (hc : ∀ i, v i c = 1) {W : ℝ} (hn : 0 ≤ W) (hW : ∀ i, util (v i) F ≤ W) (i j : A) :
    (x j c : ℝ) ≤ x i c + (W + 1) := by
  by_cases hz : 0 < x j c
  · have h1 : 0 ≤ ∑ z ∈ Finset.univ.erase c, v i z * x j z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hv i z) (Nat.cast_nonneg _)
    have h2 : (∑ z ∈ Finset.univ.erase c, v i z * x i z) ≤ util (v i) F := by
      rw [util_parts (v i) F c]
      apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (hv i c) (Nat.cast_nonneg _)))
      apply Finset.sum_le_sum
      intro z hz'
      apply mul_le_mul_of_nonneg_left _ (hv i z)
      apply Nat.cast_le.mpr
      have := (Finset.single_le_sum (f := fun a => x a z)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (h z).le
      simpa [stock, Finset.ne_of_mem_erase hz'] using this
    have h3 := he i j c hz
    rw [util_parts (v i) (x i) c, util_parts (v i) (x j) c, hc, one_mul, one_mul] at h3
    linarith [hW i]
  · have : x j c = 0 := Nat.eq_zero_of_not_pos hz
    simp [this]; positivity

theorem all_hold_coin [Nonempty A] {v : A → G → ℝ} {F : G → ℕ} {c : G} {K : ℕ}
    {x : A → G → ℕ} (h : Complete x (stock F c K)) (he : EFX v x)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, v i c = 1)
    {W : ℝ} (hn : 0 ≤ W) (hW : ∀ i, util (v i) F ≤ W)
    (hK : Fintype.card A * (⌊W+1⌋₊ + 1) ≤ K) (i : A) : 0 < x i c := by
  by_contra! hi
  have hiz := Nat.eq_zero_of_le_zero hi
  have hbound (j : A) : x j c ≤ ⌊W+1⌋₊ := by
    apply (Nat.le_floor_iff (by linarith)).mpr
    simpa [hiz] using coin_range h he hv hc hn hW i j
  have hs : K ≤ Fintype.card A * ⌊W+1⌋₊ := calc
    K = ∑ a, x a c := by simpa [stock] using (h c).symm
    _ ≤ ∑ _ : A, ⌊W+1⌋₊ := Finset.sum_le_sum fun j _ => hbound j
    _ = _ := by simp
  rw [Nat.mul_add_one] at hK
  have := Fintype.card_pos (α := A)
  omega

omit [Fintype A] [DecidableEq G] in
private theorem efx_add_round {v : A → G → ℝ} {x : A → G → ℕ} (he : EFX v x)
    (u : G → ℕ) (hu : ∀ z, 0 < u z → ∀ a, 0 < x a z) : EFX v (fun i => x i + u) := by
  intro a b z hz
  have hpos : 0 < x b z := by
    by_cases hh : 0 < u z
    · exact hu z hh b
    · simpa [Nat.eq_zero_of_not_pos hh] using hz
  simpa only [util_add, add_sub_right_comm, add_le_add_iff_right] using he a b z hpos

omit [Fintype A] [DecidableEq G] in
private theorem efx_of_add_round {v : A → G → ℝ} {x : A → G → ℕ} {u : G → ℕ}
    (he : EFX v (fun i => x i + u)) : EFX v x := by
  intro a b z hz
  have hh := he a b z (lt_of_lt_of_le hz (Nat.le_add_right _ _))
  simpa only [util_add, add_sub_right_comm, add_le_add_iff_right] using hh

/-- One step of the exact eventual periodicity in the unit-coin tests. -/
theorem periodic_step [Nonempty A] (v : A → G → ℝ) (F : G → ℕ) (c : G) (K : ℕ)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, v i c = 1)
    (W : ℝ) (hn : 0 ≤ W) (hW : ∀ i, util (v i) F ≤ W)
    (hK : Fintype.card A * (⌊W+1⌋₊ + 1) ≤ K) :
    FeasibleEFX v (stock F c (K + Fintype.card A)) ↔ FeasibleEFX v (stock F c K) := by
  classical
  let u (z : G) : ℕ := if z = c then 1 else 0
  constructor
  · rintro ⟨x,h,he⟩
    have pos := all_hold_coin h he hv hc hn hW (hK.trans (Nat.le_add_right _ _))
    let y (a : A) (z : G) := x a z - u z
    have hxy (a : A) : y a + u = x a := by
      ext z
      have hle : u z ≤ x a z := by
        by_cases hz : z = c
        · simpa [u,hz] using (show 1 ≤ x a c from pos a)
        · simp [u,hz]
      exact Nat.sub_add_cancel hle
    refine ⟨y, ?_, efx_of_add_round (u := u) (by simpa only [hxy] using he)⟩
    intro z
    have htotal := h z
    have heq : (∑ i, x i z) = (∑ i, y i z) + Fintype.card A * u z := by
      calc
        _ = ∑ i, (y i z + u z) := Finset.sum_congr rfl fun i _ => congrFun (hxy i).symm z
        _ = _ := by simp [Finset.sum_add_distrib]
    by_cases hz : z = c <;> simp [stock,hz,u] at htotal heq ⊢ <;> omega
  · rintro ⟨x,h,he⟩
    have pos := all_hold_coin h he hv hc hn hW hK
    refine ⟨fun i => x i + u, ?_, efx_add_round he u ?_⟩
    · intro z; by_cases hz : z = c <;> simp [Pi.add_apply, Finset.sum_add_distrib, h z, stock, hz, u]
      simpa [stock] using h c
    · intro z hz i
      by_cases hzc : z = c
      · simpa [hzc] using pos i
      · simp [u,hzc] at hz

theorem periodic_residue [Nonempty A] (v : A → G → ℝ) (F : G → ℕ) (c : G) (K : ℕ)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, v i c = 1)
    (W : ℝ) (hn : 0 ≤ W) (hW : ∀ i, util (v i) F ≤ W)
    (hK : Fintype.card A * (⌊W+1⌋₊ + 1) ≤ K) :
    FeasibleEFX v (stock F c K) ↔ FeasibleEFX v
      (stock F c (Fintype.card A * (⌊W+1⌋₊ + 1) + K % Fintype.card A)) := by
  let n := Fintype.card A
  let t := ⌊W+1⌋₊ + 1
  let S := n*t + K%n
  have hstep (q : ℕ) : FeasibleEFX v (stock F c (S + n*q)) ↔ FeasibleEFX v (stock F c S) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (periodic_step v F c (S+n*q) hv hc W hn hW
        ((Nat.le_add_right (n*t) (K%n)).trans (Nat.le_add_right _ _))).trans ih
  have ht : t ≤ K / n := (Nat.le_div_iff_mul_le (Fintype.card_pos (α := A))).mpr
    (by simpa only [Nat.mul_comm] using hK)
  have heq : S + n * (K/n-t) = K := by
    have := Nat.mul_le_mul_left n ht
    have hh := Nat.mod_add_div K n
    dsimp only [S]; rw [Nat.mul_sub]; omega
  simpa only [heq] using hstep (K/n-t)

end UnitCoin
end FairInventories
