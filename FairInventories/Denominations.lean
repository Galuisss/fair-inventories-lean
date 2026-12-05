import FairInventories.SignedSlice

namespace FairInventories

open StableEF

variable {A G : Type*} [Fintype A] [Fintype G]

private def iwealth (m : G → ℤ) (b : G → ℤ) := ∑ z, m z * b z

/-- A signed trade of wealth one delivers every list of integer wealth targets
with the correct total, while conserving each physical type. -/
private theorem integer_delivery [Nonempty A] (m : G → ℤ) (J : Set G)
    (l K : G → ℤ) (hl : iwealth m l = 1) (hls : ∀ z ∉ J, l z = 0)
    (hKs : ∀ z ∉ J, K z = 0) (y : A → ℤ) (hy : ∑ a, y a = iwealth m K) :
    ∃ x : A → G → ℤ, (∀ z, ∑ a, x a z = K z) ∧ (∀ a, iwealth m (x a) = y a) ∧
      ∀ a z, z ∉ J → x a z = 0 := by
  classical
  let a₀ : A := Classical.arbitrary A
  let B (a : A) : G → ℤ := if a = a₀ then K else 0
  have bi (a : A) : iwealth m (B a) = if a = a₀ then iwealth m K else 0 := by
    by_cases ha : a = a₀ <;> simp [B,ha,iwealth]
  let e (a : A) := y a - iwealth m (B a)
  have he : ∑ a, e a = 0 := by simp [e,Finset.sum_sub_distrib,bi,hy]
  refine ⟨fun a z => B a z + e a * l z,?_,?_,?_⟩
  · intro z; simp [B,Finset.sum_add_distrib,← Finset.sum_mul,he,ite_apply]
  · intro a
    calc
      _ = iwealth m (B a) + e a * iwealth m l := by
        simp [iwealth,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]
      _ = _ := by rw [hl]; dsimp [e]; ring
  · intro a z hz; by_cases ha : a = a₀ <;> simp [B,ha,hKs z hz,hls z hz]

private theorem wealth_targets [Nonempty A] (w : A) (V d : ℤ) :
    ∃ y : A → ℤ, (∑ a, y a) = V ∧
      (∀ a, a ≠ w → y w + d ≤ y a ∧ y a ≤ y w + d + 1) ∧
      (∀ a b, a ≠ w → b ≠ w → y a ≤ y b + 1) := by
  classical
  let n := Fintype.card A
  have hn : (0 : ℤ) < n := by exact_mod_cast Fintype.card_pos (α := A)
  let q := (V+d) / n
  let r := (V+d) % n
  have hr : 0 ≤ r := Int.emod_nonneg _ hn.ne'
  have hrn : r.toNat < n := by
    exact_mod_cast (show (r.toNat : ℤ) < n by rw [Int.toNat_of_nonneg hr]; exact Int.emod_lt_of_pos _ hn)
  have hsize : r.toNat ≤ (Finset.univ.erase w).card := by
    simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; dsimp [n] at hrn; omega
  obtain ⟨S,hsub,hS⟩ := Finset.exists_subset_card_eq hsize
  have hw : w ∉ S := fun h => Finset.notMem_erase _ _ (hsub h)
  let y (a : A) := q + (if a ∈ S then (1 : ℤ) else 0) - (if a = w then d else 0)
  have he := Int.emod_add_mul_ediv (V+d) n
  refine ⟨y,?_,?_,?_⟩
  · have hcount : (∑ i, if i ∈ S then (1 : ℤ) else 0) = r := by
      simp [hS,Int.toNat_of_nonneg hr]
    simp only [y,Finset.sum_sub_distrib,Finset.sum_add_distrib,hcount, Finset.sum_ite_eq',Finset.mem_univ,
      ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change (n : ℤ) * q + r - d = V
    change r + n * q = V+d at he
    omega
  · intro a ha; by_cases h : a ∈ S <;> simp [y,hw,ha,h] <;> omega
  · intro a b ha hb; by_cases h : a ∈ S <;> by_cases h' : b ∈ S <;> simp [y,ha,hb,h,h'] <;> omega

/-- On a common integer-price face with a primitive trade, an infeasible
unbounded slice must have a physical item of denomination one. -/
theorem nonunit_price_slice [Nonempty A] (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z)
    (J : Set G) (F : G → ℕ) (m : G → ℤ) (hm : ∀ z ∈ J, 2 ≤ m z)
    (hJ : ∀ i z, z ∈ J → v i z = m z)
    (unit : ∃ l : G → ℤ, (∀ z ∉ J, l z = 0) ∧ ∑ z, m z * l z = 1) :
    ∃ M : ℕ, ∀ k, (∀ z ∈ J, M ≤ k z) → (∀ z ∉ J, k z = F z) → FeasibleEFX v k := by
  classical
  obtain ⟨l,hls,hl⟩ := unit
  let out (z : G) : ℕ := if z ∈ J then 0 else F z
  let value (i : A) := util (v i) out
  obtain ⟨w,_,hmax⟩ := Finset.exists_max_image Finset.univ value Finset.univ_nonempty
  let d := ⌈value w⌉
  have hhi (i) : value i ≤ d := (hmax i (Finset.mem_univ _)).trans (Int.le_ceil _)
  have hlo : (d : ℝ) < value w + 1 := Int.ceil_lt_add_one _
  apply eventual_efx_of_signed
  intro r
  let K (z : G) : ℤ := if z ∈ J then (r z : ℕ) else 0
  obtain ⟨y,hy,hyw,hyrest⟩ := wealth_targets w (iwealth m K) d
  obtain ⟨x,ht,hw,hout⟩ := integer_delivery m J l K hl hls (by intro z hz; simp [K,hz]) y hy
  let O (z : G) : ℤ := out z
  let X (a : A) := x a + (if a = w then O else 0)
  have hxval (i a) : intUtil (v i) (x a) = (y a : ℝ) := by
    rw [← hw a]
    simp only [intUtil,iwealth,Int.cast_sum,Int.cast_mul]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z ∈ J
    · rw [hJ i z hz]
    · simp [hout a z hz]
  have hval (i a) : intUtil (v i) (X a) = (y a : ℝ) + if a = w then value i else 0 := by
    by_cases ha : a = w <;> simp [X,ha,intUtil_add,hxval,O,value]
  have Xout (a z) (hz : z ∉ J) : X a z = if a = w then (F z : ℤ) else 0 := by
    by_cases h : a = w <;> simp [X,h,O,out,hz,hout _ _ hz]
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro a b z hex
    by_cases hab : a = b
    · subst b; linarith [hv a z]
    by_cases hb : b = w
    · subst b
      have h₁ : (y w : ℝ) + d ≤ y a := by exact_mod_cast (hyw a hab).1
      rw [hval,hval]; simp only [ite_true,ite_eq_right hab,add_zero]
      linarith [hhi a,hv a z]
    have hz : z ∈ J := by
      by_contra h
      have hp := hex.resolve_right h; simp [Xout _ _ h,hb] at hp
    have hp : 2 ≤ v a z := by rw [hJ a z hz]; exact_mod_cast hm z hz
    rw [hval,hval]
    by_cases ha : a = w
    · subst a
      have h₂ : (y b : ℝ) ≤ y w + (d : ℝ) + 1 := by exact_mod_cast (hyw b hb).2
      simp only [ite_true,ite_eq_right hb,add_zero]; linarith
    · have h₂ : (y b : ℝ) ≤ y a + 1 := by exact_mod_cast hyrest b a hb ha
      simp only [ite_eq_right ha,ite_eq_right hb,add_zero]; linarith
  · intro a z hz; rw [Xout _ _ hz]; split_ifs <;> positivity
  · intro z hz
    have heq : (∑ a, X a z) = (r z : ℕ) := by
      have hX (a : A) : X a z = x a z := by by_cases hh : a = w <;> simp [X,hh,O,out,hz]
      simp [hX,ht,K,hz]
    rw [heq]
  · intro z hz; simp [Xout _ _ hz]

end FairInventories
