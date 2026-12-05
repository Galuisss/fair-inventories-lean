import FairInventories.Basic

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G]

/-- The inventory in residue `r` after adding `u` complete rounds. -/
def stockInResidue {n : ℕ} (r : G → Fin n) (u : G → ℕ) : G → ℕ :=
  fun z => (r z : ℕ) + n * u z

def residueMinima (v : A → G → ℝ) (r : G → Fin (Fintype.card A)) : Set (G → ℕ) :=
  {u | Minimal (fun w => FeasibleEF v (stockInResidue r w)) u}

theorem residueMinima_finite (v : A → G → ℝ) (r : G → Fin (Fintype.card A)) :
    (residueMinima v r).Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hxy
  exact hne (le_antisymm hxy (hy.2 hx.1 hxy))

/-- The canonical set of inventories minimal within their residue class. -/
def basisEF (v : A → G → ℝ) : Set (G → ℕ) :=
  ⋃ r : G → Fin (Fintype.card A), stockInResidue r '' residueMinima v r

theorem basisEF_finite (v : A → G → ℝ) : (basisEF v).Finite :=
  Set.finite_iUnion fun r => (residueMinima_finite v r).image _

theorem feasibleEF_of_mem_basis {v : A → G → ℝ} {β : G → ℕ} (hb : β ∈ basisEF v) :
    FeasibleEF v β := by
  obtain ⟨r, u, hu, rfl⟩ := Set.mem_iUnion.mp hb
  exact hu.1

/-- The structural finite-basis assertion of Theorem 4.1, for signed real valuations. -/
theorem feasibleEF_iff_basis [Nonempty A] (v : A → G → ℝ) (k : G → ℕ) :
    FeasibleEF v k ↔ ∃ β ∈ basisEF v, ∃ w : G → ℕ,
      k = fun z => β z + Fintype.card A * w z := by
  constructor
  · intro h
    let n := Fintype.card A
    have hn : 0 < n := Fintype.card_pos
    let r : G → Fin n := fun z => ⟨k z % n, Nat.mod_lt _ hn⟩
    let u : G → ℕ := fun z => k z / n
    have hku : stockInResidue r u = k := funext fun z => Nat.mod_add_div _ _
    obtain ⟨m, hmu, hm⟩ := exists_minimal_le_of_wellFoundedLT
      (fun w => FeasibleEF v (stockInResidue r w)) u (hku.symm ▸ h)
    refine ⟨stockInResidue r m, Set.mem_iUnion.mpr ⟨r, m, hm, rfl⟩, fun z => u z - m z, ?_⟩
    funext z
    calc k z = (r z : ℕ) + n * u z := congrFun hku.symm z
         _ = stockInResidue r m z + n * (u z - m z) := by
           simp only [stockInResidue, Nat.mul_sub]
           have := Nat.mul_le_mul_left n (hmu z)
           omega
  · rintro ⟨β, hβ, w, rfl⟩
    exact feasibleEF_rounds v (feasibleEF_of_mem_basis hβ) w

/-- The fewest goods left unallocated by a partial envy-free allocation. -/
noncomputable def minimumDiscard (v : A → G → ℝ) (k : G → ℕ) : ℕ :=
  sInf {d | ∃ l ≤ k, FeasibleEF v l ∧ d = ∑ z, (k z - l z)}

/-- The exact disposal formula for every stock, including stocks below the stable threshold. -/
theorem minimumDiscard_eq_basis [Nonempty A] (v : A → G → ℝ) (k : G → ℕ) :
    minimumDiscard v k =
      sInf {d | ∃ β ∈ basisEF v, β ≤ k ∧ d = ∑ z, (k z - β z) % Fintype.card A} := by
  let n := Fintype.card A
  obtain ⟨β₀, hb₀, w₀, hw₀⟩ := (feasibleEF_iff_basis v 0).mp (feasibleEF_zero v)
  have hz₀ : β₀ ≤ k := by
    intro z
    have h : 0 = β₀ z + Fintype.card A * w₀ z := congrFun hw₀ z
    change β₀ z ≤ k z
    omega
  unfold minimumDiscard
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · exact ⟨_, β₀, hb₀, hz₀, rfl⟩
    rintro d ⟨β, hb, hle, rfl⟩
    let w := fun z => (k z - β z) / n
    let l := fun z => β z + n * w z
    have hrem (z) : l z + (k z - β z) % n = k z := by
      have hm := Nat.mod_add_div (k z - β z) n
      have hz : β z ≤ k z := hle z
      dsimp [l, w]
      omega
    apply Nat.sInf_le
    refine ⟨l, fun z => (Nat.le_add_right _ _).trans (hrem z).le, feasibleEF_rounds _ (feasibleEF_of_mem_basis hb) w, ?_⟩
    apply Finset.sum_congr rfl
    intro z _
    change (k z - β z) % n = k z - l z
    have := hrem z
    omega
  · refine le_csInf ?_ ?_
    · exact ⟨_, 0, fun _ => Nat.zero_le _, feasibleEF_zero v, rfl⟩
    rintro d ⟨l, hl, hf, rfl⟩
    obtain ⟨β, hb, w, hw⟩ := (feasibleEF_iff_basis v l).mp hf
    have hβ (z) : β z ≤ l z := by rw [hw]; exact Nat.le_add_right _ _
    apply le_trans (Nat.sInf_le (s := {d | ∃ β ∈ basisEF v, β ≤ k ∧
      d = ∑ z, (k z - β z) % Fintype.card A}) ⟨β, hb, fun z => (hβ z).trans (hl z), rfl⟩)
    apply Finset.sum_le_sum
    intro z _
    have hz : k z - β z = (k z - l z) + n * w z := by
      have h₁ : l z ≤ k z := hl z
      have h₂ : l z = β z + n * w z := congrFun hw z
      omega
    change (k z - β z) % n ≤ k z - l z
    rw [hz, Nat.add_mul_mod_self_left]
    exact Nat.mod_le _ _

end FairInventories
