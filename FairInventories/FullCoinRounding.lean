import FairInventories.FullLevels

namespace FairInventories.FullSupport

variable {A : Type*} [Fintype A] [Nonempty A]

/-- The class member setting the price of the upper coin level. -/
private theorem price_pivot (h : A → ℝ) (upper : A → Prop) [DecidablePred upper]
    (order : ∀ i j, upper i → ¬upper j → h i ≤ h j) :
    ∃ v, (∀ i, upper i → h i ≤ h v) ∧ ∀ j, ¬upper j → h v ≤ h j := by
  classical
  let S := Finset.univ.filter upper
  by_cases hu : S.Nonempty
  · obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image S h hu
    exact ⟨v,fun i hi => hmax i (by simp [S,hi]),fun j hj => order v j (Finset.mem_filter.mp hv).2 hj⟩
  · obtain ⟨v,_,hmin⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
    exact ⟨v,fun i hi => (hu ⟨i,by simp [S,hi]⟩).elim,fun j _ => hmin j (Finset.mem_univ _)⟩

/-- Ordinary class rounding in Appendix C. The coin price is in payment units,
while q counts whole copies of the payment good. -/
theorem ordinary_coin_rounding (h α : A → ℝ) (upper : A → Prop) [DecidablePred upper]
    (m G : ℝ) (H : ℤ) (hm : 0 < m) (hh : ∀ i, m ≤ h i ∧ h i ≤ 1)
    (close : ∀ i j, h i ≤ 2*h j) (hα : ∀ i, 0 ≤ α i ∧ h i*α i ≤ G)
    (order : ∀ i j, upper i → ¬upper j → h i ≤ h j) :
    ∃ (ℓ : A → ℝ) (q : A → ℤ),
      (∑ i,q i) = Fintype.card A * H ∧
      (∀ i j, (if upper j then 1 / h i else 0) - ℓ j ≤ (if upper i then 1 / h i else 0) - ℓ i) ∧
      (∀ i j, (q i : ℝ) + α i + ℓ i ≤ q j + α j + ℓ j + 1) ∧
      (∀ i, |(q i : ℝ)-H| ≤ (G+1)/m+1) ∧
      ∀ i, |(q i : ℝ)-H-(∑ j,α j)/Fintype.card A+α i| * h i ≤ 4 := by
  classical
  obtain ⟨v,hup,hlo⟩ := price_pivot h upper order
  let ℓ (i : A) : ℝ := if upper i then 1/h v else 0
  have pos (i) := hm.trans_le (hh i).1
  have options := coin_options_ef h upper pos (pos v) hup hlo
  have hL (i) : 0 ≤ ℓ i ∧ ℓ i ≤ 1/h v := by
    have hh := one_div_pos.mpr (pos v)
    by_cases hi : upper i <;> simp [ℓ,hi,(pos v).le]
  obtain ⟨q,hq,hqspread⟩ := balanced_rounding (fun i => α i + ℓ i) (Fintype.card A * H)
  have bound (i) : 0 ≤ α i + ℓ i ∧ α i + ℓ i ≤ (G+1)/m := by
    refine ⟨add_nonneg (hα i).1 (hL i).1,(le_div_iff₀ hm).mpr ?_⟩
    have ha := mul_le_mul_of_nonneg_right (hh i).1 (hα i).1
    have hl := (le_div_iff₀ (pos v)).mp (hL i).2
    have hl' := mul_le_mul_of_nonneg_left (hh v).1 (hL i).1
    linarith [(hα i).2]
  refine ⟨ℓ,q,hq,?_,?_,?_,?_⟩
  · intro i j; have hh := options i j; by_cases hi : upper i <;> by_cases hj : upper j <;> simpa [ℓ,hi,hj] using hh
  · intro i j; linarith [hqspread i j]
  · intro i; exact rounded_payment_bound _ q H hq hqspread bound i
  · intro i
    let n : ℝ := Fintype.card A
    have hn : 0 < n := by dsimp only [n]; exact_mod_cast Fintype.card_pos (α := A)
    have hmean : (∑ j, ℓ j) / n ≤ 1 / h v := by
      apply (div_le_iff₀ hn).mpr
      calc _ ≤ ∑ _ : A, 1/h v := Finset.sum_le_sum fun j _ => (hL j).2
           _ = _ := by simp [n,mul_comm]
    have hmean0 : 0 ≤ (∑ j,ℓ j) / n := div_nonneg (Finset.sum_nonneg fun j _ => (hL j).1) hn.le
    have hscore := rounded_score_mean_bounds (fun j => α j + ℓ j) q H hq hqspread i
    simp only [Finset.sum_add_distrib,add_div] at hscore
    let ξ := (q i : ℝ) - H - (∑ j,α j)/n + α i
    have hξ : |ξ| ≤ 1/h v + 1 := by
      apply abs_le.mpr; dsimp [ξ,n] at *; constructor <;> linarith [hscore.1,hscore.2,(hL i).1,(hL i).2]
    have hrat : 1/h v * h i ≤ 2 := by
      have := (div_le_iff₀ (pos v)).mpr (close i v); linarith [show 1/h v*h i = h i/h v by ring]
    change |ξ| * h i ≤ 4
    linarith [mul_le_mul_of_nonneg_right hξ (pos i).le,(hh i).2]

/-- Translate ceiling payments until the reserve is exhausted up to one residue.
The designated member remains at the bottom of the class. -/
theorem protected_coin_rounding (w : A) (h α : A → ℝ) (m G : ℝ) (H : ℤ)
    (hm : 0 < m) (hh : ∀ i, m ≤ h i) (hα : ∀ i, 0 ≤ α i ∧ h i*α i ≤ G) :
    ∃ (q : A → ℤ) (v : Fin (Fintype.card A)),
      (∑ i,q i) = Fintype.card A * H - v.val ∧
      (∀ i, (q w : ℝ) + α w ≤ q i + α i ∧ (q i : ℝ) + α i ≤ q w + α w + 1) ∧
      (∀ i, |(q i : ℝ)-H| ≤ G/m+2) ∧
      ∀ i, |(q i : ℝ)-H-(∑ j,α j)/Fintype.card A+α i| ≤ 2 := by
  classical
  let n := Fintype.card A
  have hn : (0:ℤ) < n := by exact_mod_cast Fintype.card_pos (α := A)
  have hnR : (0:ℝ) < n := by exact_mod_cast Fintype.card_pos (α := A)
  let P (i : A) : ℤ := ⌈α w - α i⌉
  let D := (n:ℤ)*H - ∑ i,P i
  let k := D / n
  let q (i : A) := P i + k
  let v : Fin n := ⟨(D % n).toNat,by
    have := Int.emod_lt_of_pos D hn; have := Int.emod_nonneg D hn.ne'; omega⟩
  have hv : (v.val:ℤ) = D % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')
  have hq : (∑ i,q i) = (n:ℤ)*H - v.val := by
    have he := Int.emod_add_mul_ediv D n
    simp only [q,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hv]
    change (∑ i,P i)+(n:ℤ)*(D/n) = (n:ℤ)*H - D%n
    dsimp [D] at he ⊢; omega
  have score (i) : (q w : ℝ) + α w ≤ q i + α i ∧ (q i : ℝ)+α i ≤ q w+α w+1 := by
    have hlo := Int.le_ceil (α w-α i)
    have hhi := Int.ceil_lt_add_one (α w-α i)
    simp [q,P]; constructor <;> linarith
  let avg := (∑ j, α j) / n
  have hnon : 0 ≤ avg := div_nonneg (Finset.sum_nonneg fun i _ => (hα i).1) hnR.le
  have hU (i) : α i ≤ G/m := by
    apply (le_div_iff₀ hm).mpr
    linarith [mul_le_mul_of_nonneg_right (hh i) (hα i).1,(hα i).2]
  have havg : avg ≤ G/m := by
    apply (div_le_iff₀ hnR).mpr
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hU i)
    simpa [n,mul_comm] using hs
  have sumq : (∑ i,(q i:ℝ)) = (n:ℝ)*H-v.val := by exact_mod_cast hq
  have sumα : ∑ i,α i = avg * n := (div_mul_cancel₀ _ hnR.ne').symm
  have spread (i j : A) : (q i:ℝ)+α i ≤ q j+α j+1 := by linarith [(score i).2,(score j).1]
  have hξ (i) : |(q i:ℝ)-H-avg+α i| ≤ 2 := by
    have hlow := Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun j _ => spread i j)
    have hhigh := Finset.sum_le_sum (s := (Finset.univ : Finset A)) (fun j _ => spread j i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_add_distrib,sumq,sumα] at hlow hhigh
    have hr : (v.val:ℝ) < n := by exact_mod_cast v.isLt
    change (n:ℝ)*_ ≤ _ at hlow
    apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_left (a := (n:ℝ)) _ hnR
      nlinarith [hhigh]
    · apply le_of_mul_le_mul_left (a := (n:ℝ)) _ hnR
      nlinarith [hlow,show (0:ℝ) ≤ v.val by positivity]
  refine ⟨q,v,hq,score,?_,hξ⟩
  intro i; obtain ⟨hl,hu⟩ := abs_le.mp (hξ i)
  apply abs_le.mpr; constructor <;> linarith [hU i,(hα i).1]

/-- The common integer class charge leaves the owner's cash ledger within
the prescribed error even when the protected class exports payment goods. -/
theorem common_class_charge (h α : A → ℝ) (m G δ : ℝ) (h₀ : ℝ) (k : ℤ) (t : ℕ)
    (hm : 0 < m) (hδ : 0 ≤ δ) (hh₀ : m ≤ h₀ ∧ h₀ ≤ 1)
    (hh : ∀ i, h₀ ≤ h i ∧ h i ≤ 1 ∧ |h i-h₀| ≤ δ)
    (hα : ∀ i, 0 ≤ α i ∧ h i*α i ≤ G) (hk : -(t : ℤ)-1 ≤ k ∧ k ≤ 0) :
    let avg := (∑ i,α i) / Fintype.card A
    let charge := ⌊h₀*(avg+k)⌋
    (-(t : ℝ)-2 < charge ∧ (charge : ℝ) ≤ G) ∧
      ∀ i, |h i*(avg+k)-(charge : ℝ)| ≤ 1+δ*(G/m+t+1) := by
  classical
  intro avg charge
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have h₀p : 0 < h₀ := hm.trans_le hh₀.1
  have ah (i : A) : α i ≤ G/m := by
    apply (le_div_iff₀ hm).mpr
    linarith [mul_le_mul_of_nonneg_right (hh₀.1.trans (hh i).1) (hα i).1, (hα i).2]
  have av0 : 0 ≤ avg := div_nonneg (Finset.sum_nonneg fun i _ => (hα i).1) hn.le
  have avU : avg ≤ G/m := by
    apply (div_le_iff₀ hn).mpr
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ah i)
    simpa [mul_comm] using hs
  have avg_cost : h₀*avg ≤ G := by
    change h₀*((∑ i,α i)/Fintype.card A) ≤ _
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hn).mpr
    rw [Finset.mul_sum]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      (mul_le_mul_of_nonneg_right (hh i).1 (hα i).1).trans (hα i).2)
    simpa [mul_comm] using hs
  have klo : -(t:ℝ)-1 ≤ k := by exact_mod_cast hk.1
  have khi : (k:ℝ) ≤ 0 := by exact_mod_cast hk.2
  have hk0 : (k:ℝ) ≤ h₀*k := by
    nlinarith [mul_le_mul_of_nonpos_right hh₀.2 khi]
  have base_lo : -(t:ℝ)-1 ≤ h₀*(avg+k) := by nlinarith [mul_nonneg h₀p.le av0]
  have base_hi : h₀*(avg+k) ≤ G := by nlinarith [mul_nonpos_of_nonneg_of_nonpos h₀p.le khi]
  have hf := Int.floor_le (h₀*(avg+k))
  have hc := Int.lt_floor_add_one (h₀*(avg+k))
  refine ⟨⟨by linarith, hf.trans base_hi⟩,?_⟩
  intro i
  have bnd : |avg+(k:ℝ)| ≤ G/m+t+1 := by
    apply abs_le.mpr; constructor <;> linarith
  have rem : |h₀*(avg+k)-(charge:ℝ)| ≤ 1 := by
    apply abs_le.mpr; constructor <;> linarith
  calc
    _ = |(h i-h₀)*(avg+k)+(h₀*(avg+k)-charge)| := by congr 1; ring
    _ ≤ |h i-h₀| * |avg+k| + |h₀*(avg+k)-charge| := by
      simpa [abs_mul] using abs_add_le ((h i-h₀)*(avg+k)) (h₀*(avg+k)-charge)
    _ ≤ δ*(G/m+t+1)+1 := add_le_add (mul_le_mul (hh i).2.2 bnd
      (abs_nonneg _) hδ) rem
    _ = _ := by ring

theorem cash_ledger_error {X level charge h α q H mean k ξ D : ℝ}
    (hξ : ξ = q-H-mean+α)
    (hcharge : |h*(mean+k)-charge| ≤ D) (hround : |ξ| * |h| ≤ 4) :
    |(X+level-charge+h*(α+q-H+k))-X-level| ≤ D+4 := by
  calc
    _ = |(h*(mean+k)-charge)+ξ*h| := by congr 1; rw [hξ]; ring
    _ ≤ |h*(mean+k)-charge|+|ξ*h| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul]; exact add_le_add hcharge hround

end FairInventories.FullSupport
