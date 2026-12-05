import FairInventories.FullClassLedger

namespace FairInventories.FullSupport

variable {C G : Type*} [Fintype G] [DecidableEq G]

theorem settledBundle_nonneg (M : G → ℕ) (B pool : C → G → ℕ) (c b : G)
    (X charge H shift : ℤ) (level face q : C → ℤ) (trade : C → G → ℤ)
    (hreserve : H ≤ M b)
    (hcash : ∀ i, 0 ≤ X + level i - face i - charge)
    (hpayment : ∀ i, 0 ≤ q i - (∑ z, trade i z) + shift)
    (htradeb : ∀ i, trade i b = 0)
    (htrade : ∀ i z, |trade i z| ≤ 5)
    (hsupport : ∀ i z, trade i z ≠ 0 → 5 ≤ M z) :
    ∀ i z, 0 ≤ settledBundle M B pool c b X charge H shift level face q trade i z := by
  intro i z
  have hc : 0 ≤ (Pi.single c (X + level i - face i - charge) : G → ℤ) z := by
    by_cases hz : z = c
    · subst z
      simpa only [Pi.single_eq_same] using hcash i
    · simp [Pi.single_eq_of_ne hz]
  by_cases hzb : z = b
  · subst z
    have hB : (0 : ℤ) ≤ B i b := Int.natCast_nonneg _
    have hpool : (0 : ℤ) ≤ pool i b := Int.natCast_nonneg _
    simp only [settledBundle, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, htradeb, add_zero]
    linarith [hpayment i]
  · have hmtrade : 0 ≤ (M z : ℤ) + trade i z := by
      by_cases ht : trade i z = 0
      · simp [ht]
      · have hm : (5 : ℤ) ≤ M z := by exact_mod_cast hsupport i z ht
        have hlow := (abs_le.mp (htrade i z)).1
        omega
    have hB : (0 : ℤ) ≤ B i z := Int.natCast_nonneg _
    have hpool : (0 : ℤ) ≤ pool i z := Int.natCast_nonneg _
    simp only [settledBundle, Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hzb, add_zero, sub_zero]
    linarith

theorem settledBundle_positive_source (M : G → ℕ) (B pool : C → G → ℕ) (c b : G)
    (X charge H shift : ℤ) (level face q : C → ℤ) (trade : C → G → ℤ)
    (hsupport : ∀ i z, trade i z ≠ 0 → 0 < M z) (j : C) (z : G)
    (hz : 0 < settledBundle M B pool c b X charge H shift level face q trade j z) :
    z = c ∨ z = b ∨ 0 < M z ∨ 0 < B j z ∨ 0 < pool j z := by
  by_contra! hn
  have ht : trade j z = 0 := by
    by_contra he
    exact (hsupport j z he).not_ge hn.2.2.1
  have hM : M z = 0 := Nat.eq_zero_of_le_zero hn.2.2.1
  have hB : B j z = 0 := Nat.eq_zero_of_le_zero hn.2.2.2.1
  have hp : pool j z = 0 := Nat.eq_zero_of_le_zero hn.2.2.2.2
  simp only [settledBundle, Pi.sub_apply, Pi.add_apply, hM, hB, hp, ht,
    Nat.cast_zero, Pi.single_eq_of_ne hn.1, Pi.single_eq_of_ne hn.2.1, add_zero, sub_zero] at hz
  omega

def toNatAllocation (x : C → G → ℤ) : C → G → ℕ := fun i z => (x i z).toNat

theorem toNatAllocation_cast {x : C → G → ℤ} (hx : ∀ i z, 0 ≤ x i z) (i : C) (z : G) :
    (toNatAllocation x i z : ℤ) = x i z := Int.toNat_of_nonneg (hx i z)

theorem util_toNatAllocation (v : G → ℝ) {x : C → G → ℤ}
    (hx : ∀ i z, 0 ≤ x i z) (i : C) :
    util v (toNatAllocation x i) = StableEF.intUtil v (x i) := by
  rw [← StableEF.intUtil_natCast]
  exact congrArg (StableEF.intUtil v) (funext (toNatAllocation_cast hx i))

theorem efx_toNatAllocation (v : C → G → ℝ) {x : C → G → ℤ}
    (hx : ∀ i z, 0 ≤ x i z)
    (he : ∀ i j z, 0 < x j z → StableEF.intUtil (v i) (x j) - v i z ≤ StableEF.intUtil (v i) (x i)) :
    EFX v (toNatAllocation x) := by
  intro i j z hz
  rw [util_toNatAllocation _ hx, util_toNatAllocation _ hx]
  apply he i j z
  rw [← toNatAllocation_cast hx j z]
  exact_mod_cast hz

theorem ef_toNatAllocation (v : C → G → ℝ) {x : C → G → ℤ}
    (hx : ∀ i z, 0 ≤ x i z)
    (he : ∀ i j, StableEF.intUtil (v i) (x j) ≤ StableEF.intUtil (v i) (x i)) :
    EF v (toNatAllocation x) := by
  intro i j
  rw [util_toNatAllocation _ hx, util_toNatAllocation _ hx]
  exact he i j

theorem complete_toNatAllocation [Fintype C] {x : C → G → ℤ} {k : G → ℕ}
    (hx : ∀ i z, 0 ≤ x i z) (hstock : ∀ z, (∑ i, x i z) = (k z : ℤ)) :
    Complete (toNatAllocation x) k := by
  intro z
  apply Int.natCast_inj.mp
  simpa only [Nat.cast_sum, toNatAllocation_cast hx] using hstock z

theorem feasibleEFX_of_signed [Fintype C] (v : C → G → ℝ) (x : C → G → ℤ) (k : G → ℕ)
    (hx : ∀ i z, 0 ≤ x i z) (hstock : ∀ z, (∑ i, x i z) = (k z : ℤ))
    (he : ∀ i j z, 0 < x j z → StableEF.intUtil (v i) (x j) - v i z ≤ StableEF.intUtil (v i) (x i)) :
    FeasibleEFX v k :=
  ⟨toNatAllocation x, complete_toNatAllocation hx hstock, efx_toNatAllocation v hx he⟩

end FairInventories.FullSupport
