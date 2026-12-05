import FairInventories.FullLevels
import FairInventories.FullSettlement

namespace FairInventories.FullSupport

variable {A C : Type*} [Fintype A] [Nonempty A] [DecidableEq A] [DecidableEq C]

/-- Funded physical coin accounts, with a common level in the protected class
and the lower payment prices taking the upper level in every ordinary class. -/
structure CashAccounts (f : A → C) (C₀ : C) (h : A → ℝ) (d : A → ℤ) (K : ℤ) where
  X : ℤ
  upperSet : Finset A
  level : A → ℤ
  cash : A → ℕ
  X_eq : X = (K + ∑ i, d i) / Fintype.card A
  level_eq : ∀ i, level i = if i ∈ upperSet then 1 else 0
  level_bounds : ∀ i, 0 ≤ level i ∧ level i ≤ 1
  nonneg : ∀ i, 0 ≤ X + level i - d i
  cash_eq : ∀ i, cash i = (X + level i - d i).toNat
  cash_cast : ∀ i, (cash i : ℤ) = X + level i - d i
  cash_sum : (∑ i, cash i) = K.toNat
  level_sum : (∑ i, level i) = (K + ∑ i, d i) % Fintype.card A
  protected_level : ∀ i j, f i = C₀ → f j = C₀ → level i = level j
  upper_order : ∀ i j, f i = f j → f i ≠ C₀ →
    i ∈ upperSet → j ∉ upperSet → h i ≤ h j

def CashAccounts.isUpper {f : A → C} {C₀ : C} {h : A → ℝ} {d : A → ℤ} {K : ℤ}
    (B : CashAccounts f C₀ h d K) (i : A) : Prop := i ∈ B.upperSet

instance CashAccounts.decidableIsUpper {f : A → C} {C₀ : C} {h : A → ℝ} {d : A → ℤ} {K : ℤ}
    (B : CashAccounts f C₀ h d K) : DecidablePred B.isUpper := fun _ => inferInstanceAs (Decidable (_ ∈ B.upperSet))

theorem exists_cash_accounts (f : A → C) (C₀ : C) (h : A → ℝ) (d : A → ℤ) (K : ℤ)
    (hhalf : 2 * (Finset.univ.filter (fun i => f i = C₀)).card ≤ Fintype.card A)
    (hK : 0 ≤ K)
    (financial : ∀ i, d i ≤ (K + ∑ j, d j) / Fintype.card A) :
    Nonempty (CashAccounts f C₀ h d K) := by
  classical
  let P₀ := Finset.univ.filter (fun i => f i = C₀)
  let D := K + ∑ i, d i
  let X := D / Fintype.card A
  let r := D % Fintype.card A
  have hn : (0 : ℤ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hn.ne'
  have hrlt : r < Fintype.card A := Int.emod_lt_of_pos _ hn
  obtain ⟨U, hU, hprotected, horder⟩ := choose_coin_levels P₀ h
    (r := r.toNat) (by omega) hhalf
  let level (i : A) : ℤ := if i ∈ U then 1 else 0
  have levelBounds (i : A) : 0 ≤ level i ∧ level i ≤ 1 := by
    dsimp [level]; split_ifs <;> norm_num
  have levelSum : (∑ i, level i) = r := by
    simp only [level, ← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter, nsmul_eq_mul, mul_one]
    rw [hU, Int.toNat_of_nonneg hr0]
  have nonneg (i : A) : 0 ≤ X + level i - d i := by
    have hdi : d i ≤ X := financial i
    linarith [(levelBounds i).1]
  let cash (i : A) : ℕ := (X + level i - d i).toNat
  have cashSum : (∑ i, cash i) = K.toNat := by
    apply free_coin_nat_balance d level K.toNat X r
    · rw [Int.toNat_of_nonneg hK]
      exact (by simpa [D, X, r, mul_comm] using (Int.ediv_mul_add_emod D (Fintype.card A)).symm)
    · exact levelSum
    · exact financial
    · intro i; exact (levelBounds i).1
  refine ⟨{
    X := X
    upperSet := U
    level := level
    cash := cash
    X_eq := rfl
    level_eq := fun _ => rfl
    level_bounds := levelBounds
    nonneg := nonneg
    cash_eq := fun _ => rfl
    cash_cast := fun i => Int.toNat_of_nonneg (nonneg i)
    cash_sum := cashSum
    level_sum := levelSum
    protected_level := ?_
    upper_order := ?_
  }⟩
  · intro i j hi hj
    have hiP : i ∈ P₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hjP : j ∈ P₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rcases hprotected with hsub | hdis
    · simp [level, hsub hiP, hsub hjP]
    · have hiU : i ∉ U := fun hiU => (Finset.disjoint_left.mp hdis) hiP hiU
      have hjU : j ∉ U := fun hjU => (Finset.disjoint_left.mp hdis) hjP hjU
      simp [level, hiU, hjU]
  · intro i j hij hi hiU hjU
    apply horder i hiU j hjU
    · simpa [P₀] using hi
    · have hj : f j ≠ C₀ := by simpa only [← hij] using hi
      simpa [P₀] using hj

end FairInventories.FullSupport
