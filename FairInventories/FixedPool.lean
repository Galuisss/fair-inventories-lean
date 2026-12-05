import FairInventories.UnitTests

namespace FairInventories
open UnitTests

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A] [DecidableEq G]

/-- Replacing every growing integer denomination on a failing slice by units
leaves a failing residue for the same fixed pool of outside goods. -/
theorem fixed_pool_obstruction (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z) (J : Set G)
    (g : G) (hg : g ∈ J) (hphys : PhysicalUnit v J g) (k : ℕ → G → ℕ)
    (hs : OnSlice k J) (hf : ∀ n, ¬ FeasibleEFX v (k n)) (F : G → ℕ)
    (hFJ : ∀ z ∈ J, F z = 0) (hFo : ∀ z ∉ J, F z = k 0 z) :
    ¬ (∃ M : ℕ, ∀ N ≥ M, FeasibleEFX v (UnitCoin.stock F g N)) := by
  classical
  rintro ⟨M,hM⟩
  let u := inUnits v g
  have hu i z : 0 ≤ u i z := mul_nonneg (inv_pos.mpr (hphys.1 i)).le (hv i z)
  have hu1 i : u i g = 1 := inUnits_one hphys.1 i
  let W := maxValue u F
  let a : A := Classical.arbitrary A
  have hW : 0 ≤ W := (Finset.sum_nonneg (s := Finset.univ) (f := fun z => u a z * F z)
    (fun z _ => mul_nonneg (hu a z) (Nat.cast_nonneg _))).trans (le_maxValue u F a)
  let n := Fintype.card A
  let S := n*(⌊W+1⌋₊+1)
  have tests (r : Fin n) : FeasibleEFX u (UnitCoin.stock F g (S+r)) := by
    let N := n*M + S + r
    have hNM : M ≤ N := by
      have hh : M ≤ n*M := by simpa only [Nat.mul_comm n] using Nat.le_mul_of_pos_right M (Fintype.card_pos (α := A))
      dsimp [N]; omega
    have hNS : S ≤ N := by dsimp [N]; omega
    have hres : N % n = r := by
      have hh : N = r+n*(M+(⌊W+1⌋₊+1)) := by dsimp [N,S]; ring
      rw [hh,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt]
    have htest := (UnitCoin.periodic_residue u F g N hu hu1 W hW (le_maxValue u F) hNS).mp
      ((inUnits_feasible hphys.1 _).mpr (hM N hNM))
    simpa only [show Fintype.card A = n by rfl,hres,S] using htest
  have dx (z : G) : ∃ d : ℕ, z ∈ J → 0 < d ∧ ∀ a, v a z = d * v a g := by
    by_cases hz : z ∈ J
    · obtain ⟨d,h⟩ := hphys.2 z hz; exact ⟨d,fun _ => h⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose d hd using dx
  let bound := n * (0+n*(∑ z,d z)+⌊W+1⌋₊+1)
  obtain ⟨N,hN⟩ := hs.1 g hg bound
  let K (z : G) := if z ∈ J ∧ z ≠ g then k N z else 0
  have hprice (z) (hz : 0 < K z) : 0 < d z ∧ ∀ a, u a z = d z := by
    have hzJ : z ∈ J := by by_contra h; simp [K,h] at hz
    refine ⟨(hd _ hzJ).1,?_⟩
    intro a; change (v a g)⁻¹ * v a z = _
    rw [(hd _ hzJ).2 a]; field_simp [(hphys.1 a).ne']
  have sol := UnitCoin.recover_from_tests u hu g hu1 F 0 (hFJ _ hg) rfl 0 (by simp)
    d K (by simp [K]) hprice W hW (le_maxValue _ _) tests (k N g) (hN N le_rfl)
  apply hf N
  apply (inUnits_feasible hphys.1 _).mp
  convert sol using 1
  ext z; by_cases hz : z = g
  · simp [UnitCoin.stock,hz]
  · by_cases hJ : z ∈ J
    · simp [UnitCoin.stock,K,hz,hJ,hFJ z hJ]
    · simpa [UnitCoin.stock,K,hz,hJ,hFo z hJ] using hs.2 z hJ N

end FairInventories
