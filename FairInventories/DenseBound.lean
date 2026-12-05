import FairInventories.CommonPrices
import FairInventories.FullRounding

namespace FairInventories

open StableEF

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A]

/-- Balance real accounts by a zero-total vector of integer multiples of β. -/
private theorem small_trade_rounding (W : A → ℝ) (T β : ℝ) (hβ : 0 < β) (hT : 0 ≤ T)
    (spread : ∀ a b, W a - W b ≤ T) : ∃ q : A → ℤ, (∑ a, q a) = 0 ∧
      (∀ a b, W a + q a * β - (W b + q b * β) ≤ β) ∧
      ∀ a, |q a| ≤ (⌈T/β⌉₊ : ℤ) := by
  obtain ⟨q,hq,h⟩ := FullSupport.balanced_rounding (fun a => W a / β) 0
  have hh (a b) : W a + q a * β - (W b + q b * β) ≤ β := by
    have hr := mul_le_mul_of_nonneg_right (h a b) hβ.le
    simp only [add_mul,div_mul_cancel₀ _ hβ.ne',one_mul] at hr; linarith
  have cap : T ≤ (⌈T/β⌉₊ : ℝ) * β := (div_le_iff₀ hβ).mp (Nat.le_ceil _)
  have diff (a b) : q a - q b ≤ (⌈T/β⌉₊ : ℤ) + 1 := by
    have hl : ((q a : ℝ) - q b)*β ≤ ((⌈T/β⌉₊ : ℝ)+1)*β := by
      linarith [hh a b, spread b a]
    exact_mod_cast (le_of_mul_le_mul_right hl hβ)
  refine ⟨q,hq,hh,?_⟩
  intro i
  rcases lt_trichotomy (q i) 0 with hi | hi | hi
  · have pos : ∃ j, 0 < q j := by
      by_contra! hn
      have ht := Finset.single_le_sum (f := fun j => -q j) (fun j _ => neg_nonneg.mpr (hn j)) (Finset.mem_univ i)
      simp only [Finset.sum_neg_distrib,hq,neg_zero] at ht; omega
    obtain ⟨j,hj⟩ := pos
    rw [abs_of_neg hi]; have := diff j i; omega
  · simp [hi]
  · have neg : ∃ j, q j < 0 := by
      by_contra! hp
      have ht := Finset.single_le_sum (f := q) (fun j _ => hp j) (Finset.mem_univ i)
      rw [hq] at ht; omega
    obtain ⟨j,hj⟩ := neg
    rw [abs_of_pos hi]; have := diff i j; omega

/-- Equal shares on common-price types, and highest-bid awards on all other
types, leave a bounded priced wealth spread independently of the common stocks. -/
private theorem priced_base (v : A → G → ℝ) (J : Finset G) (k : G → ℕ) (p : G → ℝ)
    (hp : ∀ z, 0 ≤ p z) (P : ℝ) (hP : ∀ z, p z ≤ P) (winner : ∀ z, ∃ a, v a z = p z)
    (R : ℕ) (ho : ∀ z ∉ J, k z ≤ R) :
    ∃ x : A → G → ℕ, Complete x k ∧ (∀ i z, z ∈ J → k z / Fintype.card A ≤ x i z) ∧
      (∀ a z, z ∉ J → 0 < x a z → v a z = p z) ∧
      ∀ a b, util p (x a) - util p (x b) ≤ Fintype.card G * ((R : ℝ) + 1) * P := by
  classical
  let n := Fintype.card A
  choose w hw using winner
  have avail (z : G) : ∃ S : Finset A, S.card = k z % n := by
    obtain ⟨S,_,hc⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := A))
      (show k z % n ≤ Finset.univ.card by simpa only [Finset.card_univ] using (Nat.mod_lt (k z) Fintype.card_pos).le)
    exact ⟨S,hc⟩
  choose S hS using avail
  let floorB (z : G) := if z ∈ J then k z / n else 0
  let tailB (a : A) (z : G) := if z ∈ J then (if a ∈ S z then 1 else 0) else if a = w z then k z else 0
  let x (a : A) := floorB + tailB a
  have hbound (a z) : tailB a z ≤ R+1 := by
    by_cases h : z ∈ J
    · simp only [tailB,ite_eq_left h]; split_ifs <;> omega
    · simp only [tailB,ite_eq_right h]; have := ho z h; split_ifs <;> omega
  refine ⟨x,?_,?_,?_,?_⟩
  · intro z; by_cases hz : z ∈ J
    · simpa [x,floorB,tailB,hz,Finset.sum_add_distrib,hS,n,Nat.add_comm] using Nat.mod_add_div (k z) n
    · simp [x,floorB,tailB,hz]
  · intro a z hz; simpa [x,floorB,hz,n] using Nat.le_add_right (k z / n) (tailB a z)
  · intro a z hz h; by_cases hh : a = w z
    · simpa [hh] using hw z
    · simp [x,floorB,tailB,hz,hh] at h
  · intro a b
    have hval : util p (tailB a) ≤ Fintype.card G * ((R : ℝ)+1)*P := calc
      _ ≤ ∑ _ : G, ((R : ℝ)+1)*P := by
        apply Finset.sum_le_sum; intro z _
        rw [mul_comm]; apply mul_le_mul _ (hP z) (hp z) (by positivity)
        exact_mod_cast hbound a z
      _ = _ := by simp [mul_assoc]
    have hpos : 0 ≤ util p (tailB b) := Finset.sum_nonneg fun z _ => mul_nonneg (hp z) (Nat.cast_nonneg _)
    simp only [x,util_add]; linarith

/-- Quantitative dense-price correction. A zero-sum list of integer multiples
of one small trade spends at most ⌈T/β⌉ times its coordinate size per agent. -/
theorem dense_stock_bound (v : A → G → ℝ) (J : Finset G) (k : G → ℕ) (p : G → ℝ)
    (hp : ∀ z, 0 < p z) (P : ℝ) (hP : ∀ z, p z ≤ P) (hP0 : 0 ≤ P)
    (hJ : ∀ a z, z ∈ J → v a z = p z) (hub : ∀ a z, v a z ≤ p z)
    (win : ∀ z, ∃ a, v a z = p z) (R : ℕ) (ho : ∀ z ∉ J, k z ≤ R)
    (l : G → ℤ) (hl : ∀ z ∉ J, l z = 0) (β T : ℝ) (hβ : 0 < β) (he : intUtil p l = β)
    (hsmall : ∀ z, β ≤ p z) (hT : Fintype.card G * ((R : ℝ)+1)*P ≤ T)
    (stocks : ∀ z, l z ≠ 0 → (Fintype.card A : ℤ) * (⌈T/β⌉₊ : ℤ) * |l z| ≤ k z) :
    FeasibleEFX v k := by
  classical
  obtain ⟨x,hx,hfloor,hown,hspread⟩ := priced_base v J k p (fun z => (hp z).le) P hP win R ho
  have hT0 : 0 ≤ T := (by positivity : 0 ≤ Fintype.card G * ((R : ℝ)+1)*P).trans hT
  obtain ⟨q,hq,hgap,habs⟩ := small_trade_rounding (fun a => util p (x a)) T β hβ hT0
    (fun a b => (hspread a b).trans hT)
  let X (a : A) (z : G) : ℤ := x a z + q a * l z
  have hnon (a z) : 0 ≤ X a z := by
    by_cases hzero : l z = 0
    · simp [X,hzero]
    have hz : z ∈ J := by by_contra h; exact hzero (hl z h)
    have h₁ := stocks z hzero
    have h₂ : ⌈T/β⌉₊ * (l z).natAbs ≤ k z / Fintype.card A := by
      apply (Nat.le_div_iff_mul_le Fintype.card_pos).mpr
      exact_mod_cast (show (⌈T/β⌉₊ : ℤ) * (l z).natAbs * Fintype.card A ≤ k z by
        simpa [Int.natCast_natAbs,mul_comm,mul_left_comm,mul_assoc] using h₁)
    have h₃ : (⌈T/β⌉₊ : ℤ) * |l z| ≤ x a z := by rw [← Int.natCast_natAbs]; exact_mod_cast h₂.trans (hfloor a z hz)
    have h₄ : |q a * l z| ≤ (⌈T/β⌉₊ : ℤ) * |l z| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (habs a) (abs_nonneg _)
    have hh := (abs_le.mp (h₄.trans h₃)).1
    dsimp [X]; omega
  have hoff (i z) (hz : z ∉ J) : X i z = x i z := by simp [X,hl _ hz]
  have hval (i) : intUtil p (X i) = util p (x i) + q i * β := by
    rw [← he]
    simp [intUtil,util,X,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]
  have hrobust := signedRobust_of_prices v p J X hJ hub (fun i z _ => hnon i z)
    (fun a z hz hh => hown a z hz (by simpa [hoff _ _ hz] using hh))
    (fun a b z => by rw [hval,hval]; exact (hgap b a).trans (hsmall z))
  let Y (a : A) (z : G) := (X a z).toNat
  have hY (a z) : (Y a z : ℤ) = X a z := Int.toNat_of_nonneg (hnon a z)
  have hu (a b) : util (v a) (Y b) = intUtil (v a) (X b) := by
    rw [← intUtil_natCast]; exact congrArg _ (funext (hY b))
  refine ⟨Y,?_,?_⟩
  · intro z
    have hsum : ((∑ a, Y a z : ℕ) : ℤ) = (k z : ℤ) := by
      simp only [Nat.cast_sum,hY,X,Finset.sum_add_distrib,← Finset.sum_mul,hq,zero_mul,add_zero]
      exact_mod_cast hx z
    exact_mod_cast hsum
  · intro a b z hz
    rw [hu,hu]; apply hrobust a b z
    left; rw [← hY]; exact_mod_cast hz

end FairInventories
