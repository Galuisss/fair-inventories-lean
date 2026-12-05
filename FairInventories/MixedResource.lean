import FairInventories.MixedResidues
import FairInventories.MixedAdditions
import FairInventories.Charity

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

theorem allocated_add (x y : A → G → ℕ) (z : G) :
    allocated (fun a => x a + y a) z = allocated x z + allocated y z := by
  simp [allocated, Finset.sum_add_distrib]

theorem allocated_single_le (x : A → G → ℕ) (a : A) (z : G) :
    x a z ≤ allocated x z := by
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (x i z)) (Finset.mem_univ a)

theorem poor_residue_split (k q b d : ℕ) (hd : 0 < d) (hk : q * (q + b) ≤ k) :
    ∃ award tail rounds : ℕ,
      q * award + tail + d * rounds = k ∧
      q * award + tail < q * (q + b) + d ∧
      (0 < q → tail + b + 1 ≤ award) := by
  by_cases hq : q = 0
  · subst q
    have hc := Nat.div_add_mod k d
    exact ⟨0, k % d, k / d, by omega, by simpa using Nat.mod_lt k hd, by omega⟩
  · let K := mixedResidueK k q b d
    have hs := mixedResidueK_spec k q b d hd hk
    have hc := mixedResidueK_conservation k q b d
    have hdiv := mixedResidueK_stock_left k q b d hd hk
    refine ⟨K / q, K % q, (k - K) / d, ?_, ?_, fun _ => mixedResidueK_gap k q b d (Nat.pos_of_ne_zero hq)⟩
    · have he : d * ((k - K) / d) = k - K := Nat.mul_div_cancel' hdiv
      change q * (K / q) + K % q = K at hc
      have hK : K ≤ k := hs.2.2.1
      omega
    · exact hc.le.trans_lt hs.2.1

theorem mixed_resource_margin (n q b H A₀ : ℕ)
    (hA : 2 * (n + q ^ 2) * H + n * b + 2 * q * b + q ^ 2 + n ≤ A₀)
    (s bank aux menu : ℕ) (hseed : s ≤ bank + q * b)
    (haux : aux ≤ n * (2 * H + b)) (hmenu : menu ≤ 2 * q ^ 2 * H) :
    s + aux + menu + (q ^ 2 + q * b + n) ≤ bank + A₀ := by
  nlinarith

theorem util_le_count {v : G → ℝ} {x : G → ℕ} (hv : ∀ z, v z ≤ 1) :
    util v x ≤ (∑ z, x z : ℕ) := by
  calc
    _ ≤ ∑ z, (x z : ℝ) := Finset.sum_le_sum fun z _ =>
      (by simpa using mul_le_mul_of_nonneg_right (hv z) (Nat.cast_nonneg (x z) : (0 : ℝ) ≤ x z))
    _ = _ := by push_cast; rfl

end FairInventories
