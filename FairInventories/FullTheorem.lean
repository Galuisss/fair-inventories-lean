import FairInventories.FullMainMulti
import FairInventories.MixedGeneral
import FairInventories.Selection
import FairInventories.FullNormalization
import FairInventories.ProfileParameters

namespace FairInventories.FullSupport

variable {A G : Type* } [Fintype A] [Nonempty A] [Fintype G] [Nonempty G]
    [DecidableEq A] [DecidableEq G]

noncomputable def columnMax (a : A → G → ℝ) (z : G) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => a i z)

noncomputable def profileMax (a : A → G → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (columnMax a)

theorem le_columnMax (a : A → G → ℝ) (i : A) (z : G) : a i z ≤ columnMax a z :=
  Finset.le_sup' (fun i => a i z) (Finset.mem_univ i)

theorem columnMax_attained (a : A → G → ℝ) (z : G) : ∃ i,a i z = columnMax a z := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => a i z)
  exact ⟨i,hi.symm⟩

theorem columnMax_le_profileMax (a : A → G → ℝ) (z : G) : columnMax a z ≤ profileMax a :=
  Finset.le_sup' _ (Finset.mem_univ z)

theorem entry_le_profileMax (a : A → G → ℝ) (i : A) (z : G) : a i z ≤ profileMax a :=
  (le_columnMax a i z).trans (columnMax_le_profileMax a z)

theorem profileMax_le (a : A → G → ℝ) (P : ℝ) (hP : ∀ i z,a i z ≤ P) : profileMax a ≤ P := by
  apply Finset.sup'_le
  intro z _
  apply Finset.sup'_le
  intro i _
  exact hP i z

theorem eta_ge (a : A → G → ℝ) (m : ℝ) (hm : m ≤ 1)
    (hmin : ∀ i z,0 < a i z → m ≤ a i z) : m ≤ eta a := by
  unfold eta
  have hmem := Finset.min'_mem _ (Finset.insert_nonempty (1:ℝ)
    (((Finset.univ:Finset (A×G)).image (fun (i,z) => a i z)).filter (0 < ·)))
  rcases Finset.mem_insert.mp hmem with h|h
  · simpa only [h] using hm
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    have hp := (Finset.mem_filter.mp h).2
    rw [←hi] at hp ⊢
    exact hmin i.1 i.2 hp

/-- The actual finite shifted-bank parameters for a profile in coin units. -/
noncomputable def coinBank (v : A → G → ℝ) (c : G)
    (hv : ∀ i z,0 ≤ v i z) (hc : ∀ i,0 < v i c) :
    BankProfile (coinUnits v c) (Fintype.card G) (eta (coinUnits v c)) (profileMax (coinUnits v c)) := by
  let a := coinUnits v c
  have ha : ∀ i z,0 ≤ a i z := coinUnits_nonneg v c hv hc
  have hP : 1 ≤ profileMax a := by
    obtain ⟨i⟩ := ‹Nonempty A›
    have he : a i c = 1 := coinUnits_self v c hc i
    linarith [entry_le_profileMax a i c]
  exact Classical.choice (exists_bank_profile a (Fintype.card_pos : 1 ≤ Fintype.card G)
    (eta_bounds a).1 (eta_bounds a).2 hP ha (entry_le_profileMax a)
    (fun i z hz => eta_le_entry a i z hz))

/-- The explicit coin-stock threshold, independent of every outside stock. -/
noncomputable def fullSupportThreshold (v : A → G → ℝ) (c : G)
    (hv : ∀ i z,0 ≤ v i z) (hc : ∀ i,0 < v i c) : ℕ :=
  let a := coinUnits v c
  let B := coinBank v c hv hc
  budget (Fintype.card A) (Fintype.card G) (eta a) (profileMax a) c B.R B.K (columnMax a)

theorem fullSupportThreshold_bound (v : A → G → ℝ) (c : G)
    (hv : ∀ i z,0 ≤ v i z) (hc : ∀ i,0 < v i c) :
    (fullSupportThreshold v c hv hc:ℝ) ≤
      14000 * (Fintype.card A:ℝ)^3 * (Fintype.card G:ℝ)^2 *
        profileMax (coinUnits v c)/eta (coinUnits v c) := by
  let a := coinUnits v c
  let B := coinBank v c hv hc
  apply budget_le c B.R B.K (columnMax a) Fintype.card_pos Fintype.card_pos le_rfl
    (eta_bounds a).1 (eta_bounds a).2
  · obtain ⟨i⟩ := ‹Nonempty A›
    have he : a i c = 1 := coinUnits_self v c hc i
    linarith [entry_le_profileMax a i c]
  · intro z
    refine ⟨?_,columnMax_le_profileMax a z⟩
    obtain ⟨i,hi⟩ := columnMax_attained a z
    rw [←hi]; exact coinUnits_nonneg v c hv hc i z
  · exact B.R_bound
  · exact B.K_bound

theorem coinUnits_rowNormalized (v : A → G → ℝ) (c : G) (hc : ∀ i,0 < v i c) :
    coinUnits (rowNormalized v) c = coinUnits v c := by
  funext i z
  unfold coinUnits rowNormalized
  exact mul_div_mul_left _ _ (rowMultiplier_pos _).ne'

/-- The paper's row-normalized least-positive parameter controls the entire
explicit threshold by a quadratic inverse dependence. -/
theorem fullSupportThreshold_eta_bound (v : A → G → ℝ) (c : G)
    (hv : ∀ i z,0 ≤ v i z) (hc : ∀ i,0 < v i c) :
    (fullSupportThreshold v c hv hc:ℝ) ≤
      14000 * (Fintype.card A:ℝ)^3 * (Fintype.card G:ℝ)^2/(eta (rowNormalized v))^2 := by
  let η := eta (rowNormalized v)
  let a := coinUnits v c
  have hη : 0 < η := (eta_bounds _).1
  have hcoin (i : A) : 0 < rowNormalized v i c := mul_pos (rowMultiplier_pos _) (hc i)
  have hbounds (i : A) (z : G) : a i z ≤ 1/η ∧ (0 < a i z → η ≤ a i z) := by
    have hh := coinUnits_bounds (rowNormalized v) c hη hcoin
      (fun i z => (rowNormalized_bounds v hv i z).2)
      (fun i z hz => eta_le_entry (rowNormalized v) i z hz) i z
    simpa only [coinUnits_rowNormalized v c hc] using hh
  have hP : profileMax a ≤ 1/η := profileMax_le a _ (fun i z => (hbounds i z).1)
  have hm : η ≤ eta a := eta_ge a η (eta_bounds _).2 (fun i z => (hbounds i z).2)
  have hratio := coin_ratio_le hη hm hP
  have hconstant : 0 ≤ 14000 * (Fintype.card A:ℝ)^3 * (Fintype.card G:ℝ)^2 := by positivity
  calc
    _ ≤ 14000 * (Fintype.card A:ℝ)^3 * (Fintype.card G:ℝ)^2 * profileMax a/eta a :=
      fullSupportThreshold_bound v c hv hc
    _ ≤ 14000 * (Fintype.card A:ℝ)^3 * (Fintype.card G:ℝ)^2/η^2 := by
      have hmul := mul_le_mul_of_nonneg_left hratio hconstant
      convert hmul using 1 <;> ring

/-- Every live column outside the coin ray reaches the price of one coin. -/
def QualifyingCoin (v : A → G → ℝ) (c : G) : Prop :=
  ∀ z, (∃ i, 0 < v i z) → (¬ ∃ r : ℝ, 0 < r ∧ ∀ i, v i z = r * v i c) →
    ∃ i, v i c ≤ v i z

theorem qualifyingCoin_in_units (v : A → G → ℝ) (c : G)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, 0 < v i c) (hq : QualifyingCoin v c) :
    ∀ z, (¬ ∀ i j, coinUnits v c i z = coinUnits v c j z) →
      ∃ i, 1 ≤ coinUnits v c i z := by
  intro z hnonconstant
  have live : ∃ i, 0 < v i z := by
    by_contra hn
    have hz (i : A) : v i z = 0 := by
      have hi : ¬ 0 < v i z := fun hi => hn ⟨i, hi⟩
      linarith [hv i z]
    apply hnonconstant
    intro i j
    simp [coinUnits, hz]
  have offRay : ¬ ∃ r : ℝ, 0 < r ∧ ∀ i, v i z = r * v i c := by
    rintro ⟨r, _, hr⟩
    apply hnonconstant
    intro i j
    simp [coinUnits, hr, (hc i).ne', (hc j).ne']
  obtain ⟨i, hi⟩ := hq z live offRay
  exact ⟨i, (le_div_iff₀ (hc i)).mpr (by simpa using hi)⟩

theorem qualifyingCoin_of_live_witness (v : A → G → ℝ) (c : G)
    (hw : ∀ z, (∃ i, 0 < v i z) → ∃ i, v i c ≤ v i z) : QualifyingCoin v c :=
  fun z hz _ => hw z hz

/-- An explicit polynomial stock bound in the original coin units. -/
noncomputable def fullCoinStockBound (v : A → G → ℝ) (c : G) : ℕ :=
  ⌈14000 * (Fintype.card A : ℝ)^3 * (Fintype.card G : ℝ)^2 *
    profileMax (coinUnits v c) / eta (coinUnits v c)⌉₊

/-- A uniform explicit stock bound for every qualifying full-support coin. -/
noncomputable def fullSupportStockBound (v : A → G → ℝ) : ℕ :=
  ⌈14000 * (Fintype.card A : ℝ)^3 * (Fintype.card G : ℝ)^2 /
    (eta (rowNormalized v))^2⌉₊

theorem fullSupportThreshold_le_coinStockBound (v : A → G → ℝ) (c : G)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, 0 < v i c) :
    fullSupportThreshold v c hv hc ≤ fullCoinStockBound v c := by
  have hb := fullSupportThreshold_bound v c hv hc
  have hceil := Nat.le_ceil (14000 * (Fintype.card A : ℝ)^3 * (Fintype.card G : ℝ)^2 *
    profileMax (coinUnits v c) / eta (coinUnits v c))
  change (fullSupportThreshold v c hv hc : ℕ) ≤ ⌈_⌉₊
  exact_mod_cast hb.trans hceil

theorem fullSupportThreshold_le_stockBound (v : A → G → ℝ) (c : G)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, 0 < v i c) :
    fullSupportThreshold v c hv hc ≤ fullSupportStockBound v := by
  have hb := fullSupportThreshold_eta_bound v c hv hc
  have hceil := Nat.le_ceil (14000 * (Fintype.card A : ℝ)^3 * (Fintype.card G : ℝ)^2 /
    (eta (rowNormalized v))^2)
  change (fullSupportThreshold v c hv hc : ℕ) ≤ ⌈_⌉₊
  exact_mod_cast hb.trans hceil

/-- Complete EFX from the original valuation matrix and the explicit cut/batch
threshold. The finite shifted-bank profile is constructed internally. -/
theorem feasibleEFX_of_fullSupportThreshold (v : A → G → ℝ) (c : G)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, 0 < v i c) (hq : QualifyingCoin v c)
    (k : G → ℕ) (hk : fullSupportThreshold v c hv hc ≤ k c) : FeasibleEFX v k := by
  let a := coinUnits v c
  let B := coinBank v c hv hc
  have ha : ∀ i z, 0 ≤ a i z := coinUnits_nonneg v c hv hc
  have hP : 1 ≤ profileMax a := by
    obtain ⟨i⟩ := ‹Nonempty A›
    have he : a i c = 1 := coinUnits_self v c hc i
    linarith [entry_le_profileMax a i c]
  have hp : ∀ z, 0 ≤ columnMax a z := by
    intro z
    obtain ⟨i, hi⟩ := columnMax_attained a z
    rw [← hi]
    exact ha i z
  have hstock : budget (Fintype.card A) (Fintype.card G) (eta a) (profileMax a)
      c B.R B.K (columnMax a) ≤ k c := hk
  have hresult := feasibleEFX_profile a c B k (columnMax a) Fintype.card_pos le_rfl
    (eta_bounds a).1 (eta_bounds a).2 hP (coinUnits_self v c hc) ha
    (fun i z hz => eta_le_entry a i z hz) hp (le_columnMax a) (columnMax_attained a)
    (columnMax_le_profileMax a) (qualifyingCoin_in_units v c hv hc hq) hstock
  exact (feasibleEFX_coinUnits_iff v c hc k).mp hresult

/-- The full-support conclusion of Theorem 3.1, for arbitrary outside stocks. -/
theorem full_support_sufficient (v : A → G → ℝ) (c : G)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, 0 < v i c) (hq : QualifyingCoin v c) :
    Sufficient (FeasibleEFX v) {c} := by
  refine ⟨fullSupportThreshold v c hv hc, ?_⟩
  intro k hk
  exact feasibleEFX_of_fullSupportThreshold v c hv hc hq k (hk c (Set.mem_singleton c))

theorem full_support_explicit_threshold (v : A → G → ℝ) (c : G)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, 0 < v i c) (hq : QualifyingCoin v c) :
    ∃ M : ℕ, (M : ℝ) ≤ 14000 * (Fintype.card A : ℝ)^3 * (Fintype.card G : ℝ)^2 *
      profileMax (coinUnits v c) / eta (coinUnits v c) ∧
      ∀ k : G → ℕ, M ≤ k c → FeasibleEFX v k :=
  ⟨fullSupportThreshold v c hv hc, fullSupportThreshold_bound v c hv hc,
    feasibleEFX_of_fullSupportThreshold v c hv hc hq⟩

theorem feasibleEFX_of_fullCoinStockBound (v : A → G → ℝ) (c : G)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, 0 < v i c) (hq : QualifyingCoin v c)
    (k : G → ℕ) (hk : fullCoinStockBound v c ≤ k c) : FeasibleEFX v k :=
  feasibleEFX_of_fullSupportThreshold v c hv hc hq k
    ((fullSupportThreshold_le_coinStockBound v c hv hc).trans hk)

theorem feasibleEFX_of_fullSupportStockBound (v : A → G → ℝ) (c : G)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, 0 < v i c) (hq : QualifyingCoin v c)
    (k : G → ℕ) (hk : fullSupportStockBound v ≤ k c) : FeasibleEFX v k :=
  feasibleEFX_of_fullSupportThreshold v c hv hc hq k
    ((fullSupportThreshold_le_stockBound v c hv hc).trans hk)

/-- Any full-support column minimizing total value among the live columns
satisfies the theorem's price qualification. -/
theorem minimum_sum_column_sufficient (v : A → G → ℝ) (c : G)
    (hv : ∀ i z, 0 ≤ v i z) (hc : ∀ i, 0 < v i c)
    (hsum : ∀ z, (∃ i, 0 < v i z) → (∑ i, v i c) ≤ ∑ i, v i z) :
    Sufficient (FeasibleEFX v) {c} := by
  apply full_support_sufficient v c hv hc
  intro z hz _
  obtain ⟨i, hi⟩ := minimum_sum_witness v c z hc (hsum z hz)
  exact ⟨i, by simpa only [one_mul] using (le_div_iff₀ (hc i)).mp hi⟩

/-- In a strictly positive profile a minimum-sum column always qualifies. -/
theorem exists_positive_coin_sufficient (v : A → G → ℝ) (hv : ∀ i z, 0 < v i z) :
    ∃ c, Sufficient (FeasibleEFX v) {c} := by
  obtain ⟨c, hc, hq⟩ := exists_coin_witness v hv
  refine ⟨c, full_support_sufficient v c (fun i z => (hv i z).le) hc ?_⟩
  intro z _ _
  obtain ⟨i, hi⟩ := hq z
  exact ⟨i, by simpa only [one_mul] using (le_div_iff₀ (hc i)).mp hi⟩

end FairInventories.FullSupport


namespace FairInventories

/-- Every finite nonnegative additive profile has a type whose abundance
ensures complete EFX for every inventory of the other goods. -/
theorem exists_sufficient_EFX_type {A G : Type*} [Fintype A] [Nonempty A]
    [Fintype G] [Nonempty G] (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z) :
    ∃ c, Sufficient (FeasibleEFX v) {c} := by
  classical
  apply select_one_type v hv
  · exact fun c hc => mixed_type_sufficient v hv c hc
  · intro c hc hw
    exact FullSupport.full_support_sufficient v c hv hc
      (FullSupport.qualifyingCoin_of_live_witness v c hw)

end FairInventories
