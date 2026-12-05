import FairInventories.UnitCoin
import FairInventories.Charity

namespace FairInventories
namespace UnitCoin

variable {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]

def wealth (C : Finset G) (m : G → ℕ) (b : G → ℕ) := ∑ z ∈ C, m z * b z

def outside (C : Finset G) (b : G → ℕ) (z : G) : ℕ := if z ∈ C then 0 else b z

theorem wealth_total (C : Finset G) (m : G → ℕ) {x : A → G → ℕ} {k : G → ℕ} (hx : Complete x k) :
    ∑ a, wealth C m (x a) = wealth C m k := by
  unfold wealth; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _; rw [← Finset.mul_sum,hx z]

theorem utility_split (C : Finset G) (m : G → ℕ) (v : G → ℝ) (b : G → ℕ)
    (h : ∀ z ∈ C, v z = m z) :
    util v b = (wealth C m b : ℝ) + util v (outside C b) := by
  classical
  unfold util wealth
  rw [Nat.cast_sum]
  calc
    _ = ∑ z, ((if z ∈ C then ((m z : ℝ) * b z) else 0) + v z * outside C b z) := by
      apply Finset.sum_congr rfl; intro z _
      by_cases hz : z ∈ C <;> simp [outside,hz,h z]
    _ = _ := by simp [Finset.sum_add_distrib,Finset.sum_ite_mem]

theorem wealth_range (C : Finset G) (m : G → ℕ) {v : A → G → ℝ} {x : A → G → ℕ} {k : G → ℕ}
    (hx : Complete x k) (he : EFX v x) (hv : ∀ i z, 0 ≤ v i z)
    (hm : ∀ i z, z ∈ C → v i z = m z) {W : ℝ} (hW : ∀ i, util (v i) (outside C k) ≤ W)
    (d : ℕ) (hd : ∀ z ∈ C, m z ≤ d) (i j : A) :
    (wealth C m (x j) : ℝ) ≤ wealth C m (x i) + (W+d) := by
  have hnon (a) : 0 ≤ util (v i) (outside C (x a)) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hv i z) (Nat.cast_nonneg _)
  have hle (a) : outside C (x a) ≤ outside C k := by
    intro z; by_cases hz : z ∈ C
    · simp [outside,hz]
    · simp only [outside,ite_eq_right hz]
      exact (Finset.single_le_sum (f := fun i => x i z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans (hx z).le
  have hout := ((util_mono (hv i)) (hle i)).trans (hW i)
  by_cases h : ∃ z ∈ C, 0 < x j z
  · obtain ⟨z,hz,hp⟩ := h
    have hh := he i j z hp
    rw [utility_split C m _ _ (hm i), utility_split C m _ (x i) (hm i),hm i z hz] at hh
    have hdz : (m z : ℝ) ≤ d := by exact_mod_cast hd z hz
    linarith [hnon j]
  · push Not at h
    have hzero : wealth C m (x j) = 0 := Finset.sum_eq_zero (fun z hz => by simp [Nat.eq_zero_of_le_zero (h z hz)])
    have hW' := (hnon i).trans hout
    simp only [hzero,Nat.cast_zero]; positivity

/-- Replace common goods of integer denominations by actual unit coins when each
bundle already has a unit deletion test. -/
theorem compress_units (C : Finset G) (m : G → ℕ) (g : G) (hg : g ∈ C) (hm1 : m g = 1)
    {v : A → G → ℝ} {x : A → G → ℕ} {k : G → ℕ} (hx : Complete x k)
    (he : EFX v x) (hm : ∀ i z, z ∈ C → v i z = m z) (has : ∀ i, 0 < x i g) :
    FeasibleEFX v (stock (outside C k) g (wealth C m k)) := by
  classical
  let y (i : A) := stock (outside C (x i)) g (wealth C m (x i))
  have valuation (a i : A) : util (v a) (y i) = util (v a) (x i) := by
    rw [utility_split C m (v a) (x i) (hm a)]
    rw [util_parts (v a) (y i) g]
    have hs : (∑ z ∈ Finset.univ.erase g, v a z * (y i z : ℝ)) = util (v a) (outside C (x i)) := by
      rw [util_parts (v a) _ g]
      simp only [outside,ite_eq_left hg,Nat.cast_zero,mul_zero,zero_add]
      apply Finset.sum_congr rfl; intro z hz
      simp [y,stock,Finset.ne_of_mem_erase hz,outside]
    rw [hs]; simp [y,stock,hm _ _ hg,hm1]
  refine ⟨y,?_,?_⟩
  · intro z; by_cases hz : z = g
    · subst z; simpa [y,stock] using wealth_total C m hx
    · by_cases hC : z ∈ C <;> simp [y,stock,hz,outside,hC,hx z]
  · intro a i z hz
    rw [valuation,valuation]; by_cases h : z = g
    · subst z; exact he a i g (has i)
    · by_cases hC : z ∈ C
      · simp [y,stock,h,outside,hC] at hz
      · exact he a i z (by simpa [y,stock,outside,h,hC] using hz)

theorem forced_unit_in_every_bundle [Nonempty A] (C : Finset G) (m : G → ℕ) (g : G)
    (hg : g ∈ C) (hm1 : m g = 1)
    {v : A → G → ℝ} {x : A → G → ℕ} {k : G → ℕ} (hx : Complete x k) (he : EFX v x)
    (hv : ∀ i z, 0 ≤ v i z) (hm : ∀ i z, z ∈ C → v i z = m z)
    (W : ℝ) (hW : ∀ i, util (v i) (outside C k) ≤ W)
    (d : ℕ) (hd : ∀ z ∈ C, m z ≤ d)
    (stock_bound : ((Fintype.card A : ℝ) - 1) * (wealth (C.erase g) m k + W + d) < k g) :
    ∀ i, 0 < x i g := by
  classical
  intro i
  by_contra! hn
  have drop (b : G → ℕ) : wealth C m b = wealth (C.erase g) m b + b g := by
    rw [wealth, ← Finset.sum_erase_add C (fun z => m z * b z) hg, hm1, one_mul]; rfl
  let S := wealth (C.erase g) m k
  have hlow : wealth C m (x i) ≤ S := by
    rw [drop,Nat.eq_zero_of_le_zero hn,Nat.add_zero]
    apply Finset.sum_le_sum; intro z _
    apply Nat.mul_le_mul_left
    exact (Finset.single_le_sum (f := fun a => x a z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hx z).le
  have hlow' : (wealth C m (x i) : ℝ) ≤ S := by exact_mod_cast hlow
  have h_each (j : A) : (wealth C m (x j) : ℝ) ≤ S + W + d := by
    have hh := wealth_range C m hx he hv hm hW d hd i j
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ.erase i) (fun a _ => h_each a)
  have ht : (∑ a, (wealth C m (x a) : ℝ)) = (S : ℝ) + (k g : ℝ) := by
    exact_mod_cast (wealth_total C m hx).trans (drop k)
  have heq := Finset.sum_erase_add Finset.univ (fun a => (wealth C m (x a) : ℝ)) (Finset.mem_univ i)
  rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hsum
  change ((Fintype.card A : ℝ) - 1) * (S + W + d) < k g at stock_bound
  linarith

/-- If a unit test fails, adding arbitrarily many copies of every selected
integer denomination preserves failure for suitable stocks of the unit. -/
theorem amplify_failure [Nonempty A] (C : Finset G) (m : G → ℕ) (g : G) (hg : g ∈ C)
    (hm1 : m g = 1) (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z)
    (hm : ∀ i z, z ∈ C → v i z = m z) (F : G → ℕ) (hF : ∀ z ∈ C, F z = 0)
    (W : ℝ) (hW0 : 0 ≤ W) (hW : ∀ i, util (v i) F ≤ W)
    (r : Fin (Fintype.card A)) (fail : ¬ FeasibleEFX v
      (stock F g (Fintype.card A * (⌊W+1⌋₊ + 1) + r))) :
    ∀ L : ℕ, ∃ k, ¬ FeasibleEFX v k ∧ (∀ z ∈ C, L ≤ k z) ∧ ∀ z ∉ C, k z = F z := by
  classical
  intro L
  let n := Fintype.card A
  let d := C.sup m
  let K (z : G) := if z ∈ C then n * L else F z
  let S := wealth (C.erase g) m K
  let Q := ⌈((n : ℝ)-1) * ((S : ℝ) + W + d)⌉₊ + 1 + L + (⌊W+1⌋₊ + 1)
  let k := stock K g (n*Q+r)
  have hn : 0 < n := Fintype.card_pos
  have ks : wealth (C.erase g) m k = S := by
    apply Finset.sum_congr rfl; intro z hz; simp [k,stock,Finset.ne_of_mem_erase hz]
  have sout : outside C k = F := by
    funext z; by_cases hz : z ∈ C
    · simp [outside,hz,hF z hz]
    · have hne : z ≠ g := by rintro rfl; exact hz hg
      simp [outside,k,stock,K,hz,hne]
  have hunit : k g = n*Q+r := by simp [k,stock]
  have hsum : S = n * (∑ z ∈ C.erase g, m z * L) := by
    simp only [S,wealth]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z hz
    simp [K,Finset.mem_of_mem_erase hz,mul_left_comm]
  have hwealth : wealth C m k = n*(Q + ∑ z ∈ C.erase g, m z * L) + r := by
    unfold wealth; rw [← Finset.sum_erase_add C _ hg,hm1,one_mul]
    change wealth (C.erase g) m k + k g = _
    rw [ks,hsum,hunit]; ring
  have hlarge : n * (⌊W+1⌋₊+1) ≤ wealth C m k := by
    rw [hwealth]
    apply le_trans _ (Nat.le_add_right _ _); apply Nat.mul_le_mul_left
    dsimp [Q]; omega
  have hlo : Q ≤ n*Q := by simpa [Nat.mul_comm] using (Nat.le_mul_of_pos_right Q hn)
  refine ⟨k,?_,?_,?_⟩
  · rintro ⟨x,hx,he⟩
    have has := forced_unit_in_every_bundle C m g hg hm1 hx he hv hm W (by simpa [sout] using hW)
      d (fun z hz => Finset.le_sup hz) (by
        rw [ks,hunit]
        have hreal := Nat.le_ceil (((n : ℝ)-1) * ((S : ℝ)+W+d))
        have hstrict : ⌈((n : ℝ)-1) * ((S : ℝ)+W+d)⌉₊ < n*Q+r := by dsimp [Q] at hlo; dsimp [Q]; omega
        exact lt_of_le_of_lt hreal (by exact_mod_cast hstrict))
    have sol := compress_units C m g hg hm1 hx he hm has
    rw [sout] at sol
    have per := (periodic_residue v F g (wealth C m k) hv (fun i => by simp [hm i g hg,hm1])
      W hW0 hW hlarge).mp sol
    have hr : wealth C m k % n = r := by
      rw [hwealth,Nat.add_comm,Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt r.isLt
    exact fail (by simpa only [show Fintype.card A = n by rfl,hr] using per)
  · intro z hz; by_cases h : z = g
    · subst z; rw [hunit]; dsimp [Q] at hlo ⊢; omega
    · simp only [k,stock,Function.update_of_ne h,K,ite_eq_left hz]
      simpa [Nat.mul_comm] using Nat.le_mul_of_pos_right L hn
  · intro z hz; have hnz : z ≠ g := by rintro rfl; exact hz hg
    simp [k,stock,K,hnz,hz]

end UnitCoin
end FairInventories
