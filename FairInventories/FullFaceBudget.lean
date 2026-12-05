import FairInventories.FullBatchAllocation
import FairInventories.FullSettlement

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Fintype G]

/-- Initial integer face charges never exceed the total stock valued at its
highest per-item bids. This includes a priced common batch. -/
theorem priced_total_face_le (a : A → G → ℝ) (h : A → ℝ) (k : G → ℕ)
    (P : G → ℝ) (x : PricedAllocation a h k) (hh : ∀ i,0 ≤ h i)
    (hP : ∀ i z,a i z ≤ P z) :
    (∑ i,(x.face i:ℝ)) ≤ ∑ z,(k z:ℝ)*P z := by
  have hs (i : A) : (x.face i:ℝ) ≤ util (a i) (x.bundle i) := by
    linarith [x.owner_value i,mul_nonneg (hh i) (x.income_nonneg i)]
  calc
    _ ≤ ∑ i,util (a i) (x.bundle i) := Finset.sum_le_sum fun i _ => hs i
    _ ≤ ∑ i,∑ z,P z*(x.bundle i z:ℝ) := by
      apply Finset.sum_le_sum; intro i _
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hP i z) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      rw [← Finset.mul_sum,← Nat.cast_sum,x.complete z]; ring

/-- Any awards with nonnegative income and exact owner pricing obey the same
face bound; the comparison and deletion contracts are independent of this estimate. -/
theorem owner_priced_total_face_le (a : A → G → ℝ) (h : A → ℝ)
    (B : A → G → ℕ) (face : A → ℤ) (income : A → ℝ) (F : G → ℕ) (p : G → ℝ)
    (hstock : Complete B F) (hh : ∀ i,0 ≤ h i) (hi : ∀ i,0 ≤ income i)
    (hown : ∀ i,util (a i) (B i) = face i+h i*income i) (hp : ∀ i z,a i z ≤ p z) :
    (∑ i,(face i:ℝ)) ≤ ∑ z,(F z:ℝ)*p z := by
  calc
    _ ≤ ∑ i,util (a i) (B i) := by
      apply Finset.sum_le_sum; intro i _; linarith [hown i,mul_nonneg (hh i) (hi i)]
    _ ≤ ∑ i,∑ z,p z*(B i z:ℝ) := by
      apply Finset.sum_le_sum; intro i _
      exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hp i z) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      rw [← Finset.mul_sum,← Nat.cast_sum,hstock z]; ring

/-- Per-column alternative budgets cover the initial faces after paying for
active-column transfers. The two alternatives are the inactive stock and the
active remainder stock, respectively. -/
theorem face_and_cut_budget (S : Finset G) (n : ℕ) (hn : 1 ≤ n) (R K F : G → ℕ) (p : G → ℝ)
    (hF : ∀ z,z ∉ S → (F z:ℝ)*p z ≤ ((R z:ℝ)-1)*p z)
    (hFa : ∀ z,z ∈ S → (F z:ℝ)*p z ≤ ((n:ℝ)-1)*p z) :
    (∑ z ∈ S,(K z:ℝ)) + ((n:ℝ)-1)*(∑ z,(F z:ℝ)*p z) ≤
      ∑ z,max (((n:ℝ)-1)*((R z:ℝ)-1)*p z) ((K z:ℝ)+((n:ℝ)-1)^2*p z) := by
  classical
  have hnR : (0:ℝ) ≤ (n:ℝ)-1 := by exact_mod_cast (show 0 ≤ (n:ℤ)-1 by omega)
  have he : (∑ z ∈ S,(K z:ℝ)) = ∑ z,if z ∈ S then (K z:ℝ) else 0 := by
    simp [Finset.sum_ite_mem]
  rw [he,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : z ∈ S
  · apply le_trans _ (le_max_right ..)
    simp only [ite_eq_left hz]
    have ht := mul_le_mul_of_nonneg_left (hFa z hz) hnR
    nlinarith only [ht]
  · apply le_trans _ (le_max_left ..)
    simp only [ite_eq_right hz,zero_add]
    have ht := mul_le_mul_of_nonneg_left (hF z hz) hnR
    nlinarith only [ht]

end FairInventories.FullSupport
