import FairInventories.FullOrdinaryStage
import FairInventories.FullCashAccounts

namespace FairInventories.FullSupport

noncomputable def ProtectedStage.castMatrix {A G : Type*} [Fintype A] [Fintype G]
    {d d' : A → G → ℝ} {α : A → ℝ} {w : A} {Z : Finset G} {m : ℝ} {t : ℕ}
    (e : d = d') (P : ProtectedStage d α w Z m t) : ProtectedStage d' α w Z m t := e ▸ P

@[simp] theorem ProtectedStage.castMatrix_released {A G : Type*} [Fintype A] [Fintype G]
    {d d' : A → G → ℝ} {α : A → ℝ} {w : A} {Z : Finset G} {m : ℝ} {t : ℕ}
    (e : d = d') (P : ProtectedStage d α w Z m t) :
    (P.castMatrix e).released = P.released := by cases e; rfl

@[simp] theorem ProtectedStage.castMatrix_shift {A G : Type*} [Fintype A] [Fintype G]
    {d d' : A → G → ℝ} {α : A → ℝ} {w : A} {Z : Finset G} {m : ℝ} {t : ℕ}
    (e : d = d') (P : ProtectedStage d α w Z m t) :
    (P.castMatrix e).shift = P.shift := by cases e; rfl

@[simp] theorem ProtectedStage.castMatrix_tail {A G : Type*} [Fintype A] [Fintype G]
    {d d' : A → G → ℝ} {α : A → ℝ} {w : A} {Z : Finset G} {m : ℝ} {t : ℕ}
    (e : d = d') (P : ProtectedStage d α w Z m t) :
    (P.castMatrix e).tail = P.tail := by cases e; rfl

variable {A C G : Type*} [Fintype A] [Fintype C] [Fintype G]
    [DecidableEq A] [DecidableEq C] [DecidableEq G]

/-- Global payments and trades obtained from the actual local settlements. -/
structure GlobalStages (f : A → C) (C₀ : C) (h α : A → ℝ) (d : A → G → ℝ)
    (Z : C → Finset G) (upper : A → Prop) [DecidablePred upper]
    (w : {i : A // f i = C₀}) (released : G → ℤ) (shift tail : C → ℤ)
    (m : ℝ) (t : ℕ) where
  q : A → ℤ
  trade : A → G → ℤ
  optionPrice : A → ℝ
  trade_off : ∀ i z, z ∉ Z (f i) → trade i z = 0
  trade_bound : ∀ i z, |trade i z| ≤ 5
  trade_sum : ∀ C z, (∑ i : {i : A // f i = C}, trade i z) =
    if C = C₀ then -released z else 0
  payment_balance : ∀ C, (∑ i : {i : A // f i = C},
    (q i - ∑ z, trade i z + shift C)) + tail C =
      Fintype.card {i : A // f i = C} * (reserve t m : ℤ)
  payment_nonneg : ∀ i, 0 ≤ q i - ∑ z, trade i z + shift (f i)
  q_bound : ∀ i, |(q i : ℝ) - (reserve t m : ℝ)| ≤ (residualBound t + 1) / m + 2
  rounding_bound : ∀ C (i : {i : A // f i = C}),
    |(q i : ℝ) - (reserve t m : ℝ) - (∑ j : {j : A // f j = C}, α j) /
      Fintype.card {j : A // f j = C} + α i| * h i ≤ 4
  option_preference : ∀ i j, f i = f j →
    (if upper j then 1 / h i else 0) - optionPrice j ≤
      (if upper i then 1 / h i else 0) - optionPrice i
  comparison : ∀ i j, f i = f j →
    ((q j : ℝ) + α j + optionPrice j) - ((q i : ℝ) + α i + optionPrice i) +
      (∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ))) ≤ 1 - deviation d i
  protected_comparison : ∀ i, f i = C₀ →
    ((q w : ℝ) + α w + optionPrice w) - ((q i : ℝ) + α i + optionPrice i) +
      (∑ z, d i z * ((trade w z : ℝ) - (trade i z : ℝ))) ≤ 0

set_option maxHeartbeats 800000 in
theorem exists_global_stages (f : A → C) (onto : Function.Surjective f) (C₀ : C)
    (h α α₀ : A → ℝ) (d : A → G → ℝ) (Z : C → Finset G)
    (upper : A → Prop) [DecidablePred upper] (w : {i : A // f i = C₀})
    (m : ℝ) (t : ℕ)
    (P : ProtectedStage (fun i : {i : A // f i = C₀} => d i)
      (fun i => α₀ i) w (Z C₀) m t)
    (hm : 0 < m) (hh : ∀ i, m ≤ h i ∧ h i ≤ 1)
    (hclose : ∀ i j, f i = f j → h i ≤ 2 * h j)
    (hα : ∀ i, 0 ≤ α i ∧ h i * α i ≤ residualBound t)
    (hα₀ : ∀ i, f i = C₀ → α i = α₀ i)
    (hcard : Fintype.card G ≤ t)
    (horder : ∀ i j, f i = f j → f i ≠ C₀ → upper i → ¬upper j → h i ≤ h j)
    (hprotected : ∀ i j, f i = C₀ → f j = C₀ → (upper i ↔ upper j))
    (hd : ∀ i z, z ∉ Z (f i) → d i z = 0)
    (he : ∀ i, deviation d i ≤ 1 / 64) :
    Nonempty (GlobalStages f C₀ h α d Z upper w P.released
      (fun C => if C = C₀ then P.shift else 0)
      (fun C => if C = C₀ then P.tail else 0) m t) := by
  classical
  letI (C : C) : Nonempty {i : A // f i = C} :=
    let ⟨i, hi⟩ := onto C; ⟨⟨i, hi⟩⟩
  have ordinary (C : C) (hC : C ≠ C₀) :
      Nonempty (OrdinaryStage (fun i : {i : A // f i = C} => d i)
        (fun i => h i) (fun i => α i) (fun i => upper i) (Z C) m t) := by
    apply exists_ordinary_stage (A := {i : A // f i = C}) _ _ _ _ _ _ _ hm (fun i => hh i)
      (fun i j => hclose i j (i.property.trans j.property.symm)) (fun i => hα i) hcard
    · intro i j hi hj
      exact horder i j (i.property.trans j.property.symm) (by simpa [i.property] using hC) hi hj
    · intro i z hz
      exact hd i z (by simpa [i.property] using hz)
    · exact fun i => he i
  let O (C : C) (hC : C ≠ C₀) := Classical.choice (ordinary C hC)
  let q (i : A) : ℤ := if hi : f i = C₀ then P.q ⟨i, hi⟩ else (O (f i) hi).q ⟨i, rfl⟩
  let trade (i : A) : G → ℤ := if hi : f i = C₀ then P.trade ⟨i, hi⟩ else (O (f i) hi).trade ⟨i, rfl⟩
  let optionPrice (i : A) : ℝ := if hi : f i = C₀ then 0 else (O (f i) hi).optionPrice ⟨i, rfl⟩
  have qP (i : {i : A // f i = C₀}) : q i = P.q i := by simp [q, i.property]
  have tP (i : {i : A // f i = C₀}) : trade i = P.trade i := by simp [trade, i.property]
  have oP (i : {i : A // f i = C₀}) : optionPrice i = 0 := by simp [optionPrice, i.property]
  have qO (C : C) (hC : C ≠ C₀) (i : {i : A // f i = C}) : q i = (O C hC).q i := by
    rcases i with ⟨i, hi⟩
    subst C
    simp [q, hC]
  have tO (C : C) (hC : C ≠ C₀) (i : {i : A // f i = C}) : trade i = (O C hC).trade i := by
    rcases i with ⟨i, hi⟩
    subst C
    simp [trade, hC]
  have oO (C : C) (hC : C ≠ C₀) (i : {i : A // f i = C}) : optionPrice i = (O C hC).optionPrice i := by
    rcases i with ⟨i, hi⟩
    subst C
    simp [optionPrice, hC]
  have aP (i : {i : A // f i = C₀}) : α i = α₀ i := hα₀ i i.property
  refine ⟨{
    q := q, trade := trade, optionPrice := optionPrice
    trade_off := ?_, trade_bound := ?_, trade_sum := ?_
    payment_balance := ?_, payment_nonneg := ?_, q_bound := ?_
    rounding_bound := ?_, option_preference := ?_, comparison := ?_
    protected_comparison := ?_
  }⟩
  · intro i z hz
    by_cases hi : f i = C₀
    · simpa [trade, hi] using P.trade_off ⟨i, hi⟩ z (by simpa [hi] using hz)
    · simpa [trade, hi] using (O (f i) hi).trade_off ⟨i, rfl⟩ z hz
  · intro i z
    by_cases hi : f i = C₀
    · have hb := P.trade_bound ⟨i, hi⟩ z
      simpa [trade, hi] using hb.trans (by norm_num : (4 : ℤ) ≤ 5)
    · simpa [trade, hi] using (O (f i) hi).trade_bound ⟨i, rfl⟩ z
  · intro C z
    by_cases hC : C = C₀
    · subst C
      simpa only [tP, ite_true] using P.trade_sum z
    · simpa only [tO C hC, ite_eq_right hC] using (O C hC).trade_sum z
  · intro C
    by_cases hC : C = C₀
    · subst C
      simpa only [qP, tP, ite_true] using P.payment_balance
    · simpa only [qO C hC, tO C hC, ite_eq_right hC, add_zero] using (O C hC).payment_balance
  · intro i
    by_cases hi : f i = C₀
    · simpa [q, trade, hi] using P.payment_nonneg ⟨i, hi⟩
    · simpa [q, trade, hi] using (O (f i) hi).payment_nonneg ⟨i, rfl⟩
  · intro i
    by_cases hi : f i = C₀
    · simpa [q, hi] using P.q_bound ⟨i, hi⟩
    · have hb := (O (f i) hi).q_bound ⟨i, rfl⟩
      simpa [q, hi] using (show |((O (f i) hi).q ⟨i, rfl⟩ : ℝ) - reserve t m| ≤
        (residualBound t + 1) / m + 2 by linarith)
  · intro C i
    by_cases hC : C = C₀
    · subst C
      simp only [qP, aP]
      have hb := P.rounding_bound i
      have hp := (hh i).2
      have hnon := abs_nonneg ((P.q i : ℝ) - reserve t m -
        (∑ j : {j : A // f j = C₀}, α₀ j) / Fintype.card {j : A // f j = C₀} + α₀ i)
      nlinarith
    · simpa only [qO C hC] using (O C hC).rounding_bound i
  · intro i j hij
    by_cases hi : f i = C₀
    · have hj : f j = C₀ := hij.symm.trans hi
      have hu := hprotected i j hi hj
      simp only [optionPrice, dite_eq_left hi, dite_eq_left hj]
      by_cases hui : upper i
      · simp [hui, hu.mp hui]
      · have huj : ¬upper j := fun hj => hui (hu.mpr hj)
        simp [hui, huj]
    · let ii : {l : A // f l = f i} := ⟨i, rfl⟩
      let jj : {l : A // f l = f i} := ⟨j, hij.symm⟩
      simpa only [← oO (f i) hi ii, ← oO (f i) hi jj] using (O (f i) hi).option_preference ii jj
  · intro i j hij
    by_cases hi : f i = C₀
    · have hj : f j = C₀ := hij.symm.trans hi
      let ii : {l : A // f l = C₀} := ⟨i, hi⟩
      let jj : {l : A // f l = C₀} := ⟨j, hj⟩
      simpa only [← qP ii, ← qP jj, ← tP ii, ← tP jj, ← aP ii, ← aP jj,
        optionPrice, dite_eq_left hi, dite_eq_left hj, add_zero, deviation] using P.comparison ii jj
    · let ii : {l : A // f l = f i} := ⟨i, rfl⟩
      let jj : {l : A // f l = f i} := ⟨j, hij.symm⟩
      simpa only [← qO (f i) hi ii, ← qO (f i) hi jj, ← tO (f i) hi ii, ← tO (f i) hi jj,
        ← oO (f i) hi ii, ← oO (f i) hi jj, deviation] using (O (f i) hi).comparison ii jj
  · intro i hi
    let ii : {l : A // f l = C₀} := ⟨i, hi⟩
    simpa only [← qP ii, ← qP w, ← tP ii, ← tP w, ← aP ii, ← aP w,
      optionPrice, dite_eq_left hi, dite_eq_left w.property, add_zero] using P.protected_comparison ii

end FairInventories.FullSupport
