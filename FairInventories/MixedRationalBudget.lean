import FairInventories.MixedBudget

namespace FairInventories

@[simp, norm_cast] theorem natCeil_rat_cast (q : ℚ) : ⌈(q : ℝ)⌉₊ = ⌈q⌉₊ := by
  simp only [← Int.ceil_toNat, Rat.ceil_cast]

def rationalMixedB (η : ℚ) : ℕ := ⌈1 / η⌉₊
def rationalMixedA (n q : ℕ) (η σ : ℚ) : ℕ :=
  ⌈20 * ((n : ℚ) + (q : ℚ) ^ 2) * rationalMixedB η / σ⌉₊
def rationalMixedU (n q t : ℕ) (η σ : ℚ) : ℕ :=
  (t - 1) * (rationalMixedA n q η σ - 1)
def rationalMixedL (n q t : ℕ) (η σ : ℚ) : ℕ :=
  ⌈(rationalMixedU n q t η σ : ℚ) / η⌉₊
def rationalMixedD (n q t : ℕ) (η σ : ℚ) : ℕ :=
  (t - 1) * (rationalMixedA n q η σ + q - 1) +
    q * rationalMixedL n q t η σ + rationalMixedB η
def rationalMixedQ (n q t : ℕ) (η σ : ℚ) : ℕ :=
  ⌈(rationalMixedD n q t η σ : ℚ) / η⌉₊
def rationalMixedM (n p q t : ℕ) (η σ : ℚ) : ℕ :=
  rationalMixedA n q η σ + (2 * p - 1) * rationalMixedQ n q t η σ + p * (p - 1)
def rationalMixedSingleA (n : ℕ) (η σ : ℚ) : ℕ :=
  ⌈64 * (n : ℚ) ^ 2 * rationalMixedB η / σ⌉₊
def rationalMixedSingleM (n t : ℕ) (η σ : ℚ) : ℕ :=
  ⌈((t - 1) * (rationalMixedSingleA n η σ - 1) : ℕ) / η⌉₊

@[simp] theorem mixedB_rat (η : ℚ) : mixedB (η : ℝ) = rationalMixedB η := by
  simpa only [mixedB, rationalMixedB, Rat.cast_div, Rat.cast_one] using natCeil_rat_cast (1 / η)

@[simp] theorem mixedA_rat (n q : ℕ) (η σ : ℚ) :
    mixedA n q (η : ℝ) (σ : ℝ) = rationalMixedA n q η σ := by
  simp only [mixedA, mixedB_rat, rationalMixedA]
  have hc := natCeil_rat_cast (20 * ((n : ℚ) + (q : ℚ) ^ 2) * rationalMixedB η / σ)
  push_cast at hc
  exact hc

@[simp] theorem mixedU_rat (n q t : ℕ) (η σ : ℚ) :
    mixedU n q t (η : ℝ) (σ : ℝ) = rationalMixedU n q t η σ := by
  simp [mixedU, rationalMixedU]

@[simp] theorem mixedL_rat (n q t : ℕ) (η σ : ℚ) :
    mixedL n q t (η : ℝ) (σ : ℝ) = rationalMixedL n q t η σ := by
  simp only [mixedL, mixedU_rat, rationalMixedL]
  have hc := natCeil_rat_cast ((rationalMixedU n q t η σ : ℚ) / η)
  push_cast at hc
  exact hc

@[simp] theorem mixedD_rat (n q t : ℕ) (η σ : ℚ) :
    mixedD n q t (η : ℝ) (σ : ℝ) = rationalMixedD n q t η σ := by
  simp [mixedD, rationalMixedD]

@[simp] theorem mixedQ_rat (n q t : ℕ) (η σ : ℚ) :
    mixedQ n q t (η : ℝ) (σ : ℝ) = rationalMixedQ n q t η σ := by
  simp only [mixedQ, mixedD_rat, rationalMixedQ]
  have hc := natCeil_rat_cast ((rationalMixedD n q t η σ : ℚ) / η)
  push_cast at hc
  exact hc

@[simp] theorem mixedM_rat (n p q t : ℕ) (η σ : ℚ) :
    mixedM n p q t (η : ℝ) (σ : ℝ) = rationalMixedM n p q t η σ := by
  simp [mixedM, rationalMixedM]

@[simp] theorem mixedSingleA_rat (n : ℕ) (η σ : ℚ) :
    mixedSingleA n (η : ℝ) (σ : ℝ) = rationalMixedSingleA n η σ := by
  simp only [mixedSingleA, mixedB_rat, rationalMixedSingleA]
  have hc := natCeil_rat_cast (64 * (n : ℚ) ^ 2 * rationalMixedB η / σ)
  push_cast at hc
  exact hc

@[simp] theorem mixedSingleM_rat (n t : ℕ) (η σ : ℚ) :
    mixedSingleM n t (η : ℝ) (σ : ℝ) = rationalMixedSingleM n t η σ := by
  simp only [mixedSingleM, mixedSingleA_rat, rationalMixedSingleM]
  have hc := natCeil_rat_cast (((t - 1) * (rationalMixedSingleA n η σ - 1) : ℕ) / (η : ℚ))
  push_cast at hc
  push_cast
  exact hc

end FairInventories
