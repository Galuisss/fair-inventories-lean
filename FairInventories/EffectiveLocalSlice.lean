import FairInventories.EffectiveLocal
import FairInventories.Basis

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators
open StableEF

variable {A G : Type*} [Fintype A] [Fintype G] [DecidableEq G]

/-- The local signed test at a prescribed inventory. -/
def LocalSignedFeasible (v : A → G → ℝ) (H : Finset G) (k : G → ℕ) : Prop :=
  ∃ x : A → G → ℤ, LocalSignedEF v H x ∧
    (∀ z, ∑ a, x a z = k z) ∧ (∀ a z, z ∉ H → 0 ≤ x a z)

/-- A feasible point with the prescribed outside stock and full inventory residue. -/
def SomewhereFeasible (v : A → G → ℝ) (H : Finset G) (k : G → ℕ) : Prop :=
  ∃ k' : G → ℕ, FeasibleEF v k' ∧ (∀ z, z ∉ H → k' z = k z) ∧
    ∀ z, (Fintype.card A : ℤ) ∣ (k' z : ℤ) - k z

theorem feasible_localSigned {v : A → G → ℝ} {H : Finset G} {k : G → ℕ}
    (hk : FeasibleEF v k) : LocalSignedFeasible v H k := by
  obtain ⟨x, hx, he⟩ := hk
  refine ⟨fun a z => (x a z : ℤ), fun a b _ => ?_, ?_, ?_⟩
  · simpa only [intUtil_natCast] using he a b
  · intro z
    change (∑ a, (x a z : ℤ)) = (k z : ℤ)
    exact_mod_cast hx z
  · intro a z _
    exact Nat.cast_nonneg _

/-- The local signed test is exactly feasibility somewhere on the prescribed slice and residue. -/
theorem local_signed_test_iff_somewhere (v : A → G → ℝ) [Nonempty A]
    (H : Finset G) (k : G → ℕ) :
    LocalSignedFeasible v H k ↔ SomewhereFeasible v H k := by
  classical
  constructor
  · rintro ⟨x, hx, hxt, hxo⟩
    obtain ⟨y, hy, hyt, hyo⟩ := local_signed_repair v H x hx
    let t : G → ℤ := fun z => if z ∈ H then ∑ a, |y a z| else 0
    have hnonneg : ∀ a z, 0 ≤ y a z + t z := by
      intro a z
      by_cases hz : z ∈ H
      · have hb : |y a z| ≤ ∑ b, |y b z| :=
          Finset.single_le_sum (f := fun a => |y a z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
        dsimp [t]
        rw [if_pos hz]
        linarith [neg_abs_le (y a z)]
      · simpa [t, hz, hyo a z hz] using hxo a z hz
    let X : A → G → ℕ := fun a z => (y a z + t z).toNat
    let k' : G → ℕ := fun z => ∑ a, X a z
    have hX : ∀ a z, (X a z : ℤ) = y a z + t z := fun a z => Int.toNat_of_nonneg (hnonneg a z)
    have htotal : ∀ z, (k' z : ℤ) = (k z : ℤ) + (Fintype.card A : ℤ) * t z := by
      intro z
      dsimp [k']
      simp only [Nat.cast_sum, hX, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hyt, hxt]
    refine ⟨k', ⟨X, fun _ => rfl, ?_⟩, ?_, ?_⟩
    · intro a b
      rw [← intUtil_natCast, ← intUtil_natCast]
      simp only [hX]
      change intUtil (v a) (y b + t) ≤ intUtil (v a) (y a + t)
      simpa only [intUtil_add, add_le_add_iff_right] using hy a b
    · intro z hz
      apply Int.natCast_inj.mp
      simpa [t, hz] using htotal z
    · intro z
      exact ⟨t z, by rw [htotal]; ring⟩
  · rintro ⟨k', ⟨X, hX, hEF⟩, hout, hres⟩
    let n : ℕ := Fintype.card A
    let t : G → ℤ := fun z => ((k' z : ℤ) - k z) / n
    have hnt : ∀ z, (n : ℤ) * t z = (k' z : ℤ) - k z := fun z => Int.mul_ediv_cancel' (hres z)
    let x : A → G → ℤ := fun a z => (X a z : ℤ) - t z
    refine ⟨x, ?_, ?_, ?_⟩
    · intro a b _
      change intUtil (v a) ((fun z => (X b z : ℤ)) - t) ≤
        intUtil (v a) ((fun z => (X a z : ℤ)) - t)
      simpa only [intUtil_sub, intUtil_natCast, sub_le_sub_iff_right] using hEF a b
    · intro z
      have hc : (∑ a, (X a z : ℤ)) = k' z := by exact_mod_cast hX z
      simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
      rw [hnt]
      ring
    · intro a z hz
      have ht0 : t z = 0 := by simp [t, hout z hz]
      simp [x, ht0]

/-- Minimal signed-test inventories within one full residue. -/
def localResidueMinima (v : A → G → ℝ) (H : Finset G)
    (r : G → Fin (Fintype.card A)) : Set (G → ℕ) :=
  {u | Minimal (fun w => LocalSignedFeasible v H (stockInResidue r w)) u}

def localBasis (v : A → G → ℝ) (H : Finset G) : Set (G → ℕ) :=
  ⋃ r : G → Fin (Fintype.card A), stockInResidue r '' localResidueMinima v H r

theorem localBasis_finite (v : A → G → ℝ) (H : Finset G) : (localBasis v H).Finite := by
  apply Set.finite_iUnion
  intro r
  apply Set.Finite.image
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hxy
  exact hne (le_antisymm hxy (hy.2 hx.1 hxy))

/-- Lemma 4.2: one threshold works for every outside inventory. -/
theorem local_signed_test_at_large (v : A → G → ℝ) [Nonempty A] (H : Finset G) :
    ∃ M : ℕ, ∀ k : G → ℕ, (∀ z ∈ H, M ≤ k z) →
      (LocalSignedFeasible v H k ↔ FeasibleEF v k) := by
  classical
  have hbase : ∀ β ∈ localBasis v H, ∃ k', FeasibleEF v k' ∧
      (∀ z, z ∉ H → k' z = β z) ∧ ∀ z, (Fintype.card A : ℤ) ∣ (k' z : ℤ) - β z := by
    intro β hβ
    obtain ⟨r, u, hu, rfl⟩ := Set.mem_iUnion.mp hβ
    exact (local_signed_test_iff_somewhere v H _).mp hu.1
  choose witness hw using hbase
  let B := (localBasis_finite v H).toFinset
  let M := ∑ β : B, ∑ z, witness β.1 (by simpa only [B, Set.Finite.mem_toFinset] using β.2) z
  refine ⟨M, fun k hk => ⟨fun hlocal => ?_, feasible_localSigned⟩⟩
  let n := Fintype.card A
  have hn : 0 < n := Fintype.card_pos
  let r : G → Fin n := fun z => ⟨k z % n, Nat.mod_lt _ hn⟩
  let u : G → ℕ := fun z => k z / n
  have hku : stockInResidue r u = k := funext fun z => Nat.mod_add_div _ _
  obtain ⟨m, hmu, hm⟩ := exists_minimal_le_of_wellFoundedLT
    (fun w => LocalSignedFeasible v H (stockInResidue r w)) u (hku.symm ▸ hlocal)
  let β := stockInResidue r m
  have hβ : β ∈ localBasis v H := Set.mem_iUnion.mpr ⟨r, m, hm, rfl⟩
  let k' := witness β hβ
  obtain ⟨hk'EF, hout, hres⟩ := hw β hβ
  have hβk : ∀ z, β z ≤ k z := by
    intro z
    rw [← hku]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left n (hmu z)) _
  have hk'M : ∀ z, k' z ≤ M := by
    intro z
    have hβB : β ∈ B := by simpa [B] using hβ
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)).trans
      (Finset.single_le_sum
        (f := fun b : B => ∑ z, witness b.1 (by simpa only [B, Set.Finite.mem_toFinset] using b.2) z)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨β, hβB⟩))
  have hk'k : ∀ z, k' z ≤ k z := by
    intro z
    by_cases hz : z ∈ H
    · exact (hk'M z).trans (hk z hz)
    · change witness β hβ z ≤ k z
      rw [hout z hz]
      exact hβk z
  have hdiv : ∀ z, n ∣ k z - k' z := by
    intro z
    have hdiff : (n : ℤ) ∣ (k z : ℤ) - β z := by
      refine ⟨(u z - m z : ℕ), ?_⟩
      have hnat : k z - β z = n * (u z - m z) := by
        rw [← hku]
        change ((r z : ℕ) + n * u z) - ((r z : ℕ) + n * m z) = n * (u z - m z)
        rw [Nat.mul_sub]
        omega
      have hc : ((k z - β z : ℕ) : ℤ) = (n : ℤ) * ((u z - m z : ℕ) : ℤ) := by exact_mod_cast hnat
      simpa only [Nat.cast_sub (hβk z)] using hc
    have hz : (n : ℤ) ∣ (k z : ℤ) - k' z := by
      convert dvd_sub hdiff (hres z) using 1 <;> ring
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_sub (hk'k z)] using hz
  let rounds : G → ℕ := fun z => (k z - k' z) / n
  have hround : ∀ z, k' z + n * rounds z = k z := by
    intro z
    dsimp [rounds]
    rw [Nat.mul_div_cancel' (hdiv z)]
    exact Nat.add_sub_of_le (hk'k z)
  convert feasibleEF_rounds v hk'EF rounds using 1
  exact funext fun z => (hround z).symm

end EffectiveBasis
end FairInventories
