import FairInventories.Basic

namespace FairInventories

/-- Bounded removal of a prescribed stock residue in the branch with a zero
projection; `q` agents get the quotient and one zero projection gets the tail. -/
def mixedResidueK (k q b d : ℕ) : ℕ := q * (q + b) + (k - q * (q + b)) % d

theorem mixedResidueK_spec (k q b d : ℕ) (hd : 0 < d) (hk : q * (q + b) ≤ k) :
    q * (q + b) ≤ mixedResidueK k q b d ∧
      mixedResidueK k q b d < q * (q + b) + d ∧
      mixedResidueK k q b d ≤ k ∧ mixedResidueK k q b d % d = k % d := by
  have hm := Nat.mod_lt (k - q * (q + b)) hd
  have hle := Nat.mod_le (k - q * (q + b)) d
  refine ⟨by unfold mixedResidueK; omega, by unfold mixedResidueK; omega,
    by unfold mixedResidueK; omega, ?_⟩
  unfold mixedResidueK
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le hk]

theorem mixedResidueK_conservation (k q b d : ℕ) :
    q * (mixedResidueK k q b d / q) + mixedResidueK k q b d % q = mixedResidueK k q b d := by
  exact Nat.div_add_mod _ _

theorem mixedResidueK_gap (k q b d : ℕ) (hq : 0 < q) :
    mixedResidueK k q b d % q + b + 1 ≤ mixedResidueK k q b d / q := by
  have hlow : q + b ≤ mixedResidueK k q b d / q := by
    apply (Nat.le_div_iff_mul_le hq).2
    unfold mixedResidueK
    rw [mul_comm (q + b) q]
    exact Nat.le_add_right _ _
  have htail := Nat.mod_lt (mixedResidueK k q b d) hq
  omega

theorem mixedResidueK_stock_left (k q b d : ℕ) (hd : 0 < d) (hk : q * (q + b) ≤ k) :
    d ∣ k - mixedResidueK k q b d := by
  have hspec := mixedResidueK_spec k q b d hd hk
  exact Nat.ModEq.dvd' hspec.2.2.2

end FairInventories
