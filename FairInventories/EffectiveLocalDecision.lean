import FairInventories.EffectiveClassTest
import FairInventories.EffectiveAllocation

namespace FairInventories
namespace EffectiveBasis

open scoped BigOperators
open StableEF AlgebraicInput

variable (D : RootData) {n t : ℕ}

def assembled (H : Finset (Fin t)) (f : Fin n → Fin t → ℕ)
    (ρ : Fin n → Fin t → Fin n) (z : Fin n → Fin t → ℤ) : Fin n → Fin t → ℤ :=
  fun a k => if k ∈ H then (ρ a k : ℕ) + (n : ℤ) * z a k else (f a k : ℤ)

theorem assembled_util (v : Fin n → Fin t → RootField D) (H : Finset (Fin t))
    (f : Fin n → Fin t → ℕ) (ρ : Fin n → Fin t → Fin n) (z : Fin n → Fin t → ℤ) (a b : Fin n) :
    fieldIntUtil D (v a) (assembled H f ρ z b) =
      fieldIntUtil D (projectedRow D v H a) (fun k => (ρ b k : ℕ)) +
        fieldIntUtil D (fun k => (n : RootField D) * projectedRow D v H a k) (z b) + outsideUtil D v H f a b := by
  simp only [fieldIntUtil, outsideUtil, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ∈ H <;> simp [assembled, projectedRow, hk] <;> ring

def FieldLocalEF (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (x : Fin n → Fin t → ℤ) : Prop :=
  ∀ a b, (projectedRow D v H a = projectedRow D v H b ∨ projectedRow D v H a = 0) →
    fieldIntUtil D (v a) (x b) ≤ fieldIntUtil D (v a) (x a)

theorem fieldLocal_of_phase (v : Fin n → Fin t → RootField D) (H : Finset (Fin t))
    (f : Fin n → Fin t → ℕ) (ρ : Fin n → Fin t → Fin n) (z : Fin n → Fin t → ℤ)
    (hzero : ∀ a, projectedRow D v H a = 0 → ∀ b, outsideUtil D v H f a b ≤ outsideUtil D v H f a a)
    (hz : ∀ a b, projectedRow D v H a = projectedRow D v H b →
      fieldIntUtil D (fun k => (n : RootField D) * projectedRow D v H a k) (z b - z a) ≤
        outsideUtil D v H f a a - outsideUtil D v H f a b -
          fieldIntUtil D (projectedRow D v H a) (fun k => (ρ b k : ℕ)) +
            fieldIntUtil D (projectedRow D v H a) (fun k => (ρ a k : ℕ))) :
    FieldLocalEF D v H (assembled H f ρ z) := by
  intro a b hab
  rw [assembled_util, assembled_util]
  rcases hab with hab | ha
  · have hh := hz a b hab
    rw [fieldIntUtil_sub] at hh
    linarith
  · simp only [ha, Pi.zero_apply, mul_zero, fieldIntUtil, zero_mul, Finset.sum_const_zero, zero_add]
    exact hzero a ha b

theorem normalized_localEF_iff (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (x : Fin n → Fin t → ℤ) :
    LocalSignedEF (fun a k => embed D (normalizeRows D v H a k)) H x ↔
      FieldLocalEF D (normalizeRows D v H) H x := by
  have hzero : ∀ a, projectProfile (fun a k => embed D (normalizeRows D v H a k)) H a = 0 ↔
      projectedRow D (normalizeRows D v H) H a = 0 := by
    intro a
    constructor
    · intro h
      ext k
      have hh := congrFun h k
      by_cases hk : k ∈ H
      · simp only [projectedRow, if_pos hk, Pi.zero_apply]
        change normalizeRows D v H a k = 0
        have hh' : embed D (normalizeRows D v H a k) = 0 := by
          simpa only [projectProfile, if_pos hk, Pi.zero_apply] using hh
        apply (embed D).injective
        exact hh'.trans (map_zero (embed D)).symm
      · simp [projectedRow, hk]
    · intro h
      ext k
      have hh := congrFun h k
      by_cases hk : k ∈ H
      · have hh' : normalizeRows D v H a k = 0 := by
          simpa only [projectedRow, if_pos hk, Pi.zero_apply] using hh
        simp only [projectProfile, if_pos hk, hh', map_zero, Pi.zero_apply]
      · simp only [projectProfile, if_neg hk, Pi.zero_apply]
  constructor
  · intro hx a b hab
    have hc : valuationGroupOf (projectProfile (fun a k => embed D (normalizeRows D v H a k)) H) a =
        valuationGroupOf (projectProfile (fun a k => embed D (normalizeRows D v H a k)) H) b ∨
        projectProfile (fun a k => embed D (normalizeRows D v H a k)) H a = 0 :=
      hab.imp ((normalized_group_iff D v H a b).mpr) ((hzero a).mpr)
    have hh := hx a b hc
    apply (root_le_iff D _ _).mp
    simpa only [embed_fieldIntUtil] using hh
  · intro hx a b hab
    have hc := hab.imp ((normalized_group_iff D v H a b).mp) ((hzero a).mp)
    have hh := (root_le_iff D _ _).mpr (hx a b hc)
    simpa only [embed_fieldIntUtil] using hh

/-- Finite data tested before the independent class utility solvers. -/
def Phase (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (k : Fin t → ℕ)
    (f : Fin n → Fin t → ℕ) (ρ : Fin n → Fin t → Fin n) : Prop :=
  (∀ z, z ∉ H → ∑ a, f a z = k z) ∧
    (∀ z, z ∈ H → (n : ℤ) ∣ (∑ a, ((ρ a z : ℕ) : ℤ)) - k z) ∧
    (∀ a, projectedRow D v H a = 0 → ∀ b, outsideUtil D v H f a b ≤ outsideUtil D v H f a a) ∧
    GlobalTradeTest D v H f ρ

instance phaseDecidable (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (k : Fin t → ℕ)
    (f : Fin n → Fin t → ℕ) (ρ : Fin n → Fin t → Fin n) : Decidable (Phase D v H k f ρ) := by
  letI := decideGlobalTradeTest D v H f ρ
  unfold Phase
  infer_instance

theorem phase_to_local (v : Fin n → Fin t → RootField D) (H : Finset (Fin t)) (k : Fin t → ℕ)
    (f : Fin n → Fin t → ℕ) (ρ : Fin n → Fin t → Fin n)
    (hp : Phase D (normalizeRows D v H) H k f ρ) :
    LocalSignedFeasible (fun a z => embed D (normalizeRows D v H a z)) H k := by
  obtain ⟨hout, hres, hzero, z, hz⟩ := hp
  let X := assembled H f ρ z
  have hXfair : FieldLocalEF D (normalizeRows D v H) H X := fieldLocal_of_phase D _ H f ρ z hzero hz
  let shift : Fin t → ℤ := fun k₀ => if k₀ ∈ H then ((∑ a, X a k₀) - k k₀) / n else 0
  have hdiv : ∀ k₀, k₀ ∈ H → (n : ℤ) ∣ (∑ a, X a k₀) - k k₀ := by
    intro k₀ hk
    have htotal : (∑ a, X a k₀) - k k₀ =
        ((∑ a, ((ρ a k₀ : ℕ) : ℤ)) - k k₀) + (n : ℤ) * ∑ a, z a k₀ := by
      simp only [X, assembled, hk, ite_true, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [htotal]
    exact dvd_add (hres k₀ hk) (dvd_mul_right _ _)
  have htotal : ∀ k₀, (∑ a, (X a k₀ - shift k₀)) = k k₀ := by
    intro k₀
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hk : k₀ ∈ H
    · dsimp [shift]
      rw [if_pos hk, Int.mul_ediv_cancel' (hdiv k₀ hk)]
      ring
    · simp only [shift, hk, ite_false, mul_zero, sub_zero, X, assembled]
      exact_mod_cast hout k₀ hk
  refine ⟨fun a k₀ => X a k₀ - shift k₀, ?_, htotal, ?_⟩
  · apply (normalized_localEF_iff D v H _).mpr
    intro a b hab
    change fieldIntUtil D _ (X b - shift) ≤ fieldIntUtil D _ (X a - shift)
    simpa only [fieldIntUtil_sub, sub_le_sub_iff_right] using hXfair a b hab
  · intro a k₀ hk
    simp [shift, X, assembled, hk]


/-- Least nonnegative item residue of a signed bundle coordinate. -/
def integerResidue (n : ℕ) (hn : 0 < n) (x : ℤ) : Fin n :=
  ⟨(x % n).toNat, by
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
    have hcast : (((x % n).toNat : ℕ) : ℤ) = x % n :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hnZ.ne')
    exact_mod_cast (show (((x % n).toNat : ℕ) : ℤ) < (n : ℤ) by
      rw [hcast]
      exact Int.emod_lt_of_pos _ hnZ)⟩

theorem integerResidue_cast (n : ℕ) (hn : 0 < n) (x : ℤ) :
    ((integerResidue n hn x : ℕ) : ℤ) = x % n := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0))

/-- Every local signed witness yields one of the finite outside/residue phases. -/
theorem local_to_phase (hn : 0 < n) (v : Fin n → Fin t → RootField D)
    (H : Finset (Fin t)) (k : Fin t → ℕ)
    (hlocal : LocalSignedFeasible (fun a z => embed D (normalizeRows D v H a z)) H k) :
    ∃ F : BoundedAllocation (A := Fin n) k, ∃ ρ : Fin n → Fin t → Fin n,
      Phase D (normalizeRows D v H) H k (boundedAllocation F) ρ := by
  classical
  obtain ⟨x, hx, htotal, hnonneg⟩ := hlocal
  have hfield := (normalized_localEF_iff D v H x).mp hx
  let f : Fin n → Fin t → ℕ := fun a z => if z ∈ H then 0 else (x a z).toNat
  have hfcast : ∀ a z, z ∉ H → (f a z : ℤ) = x a z := by
    intro a z hz
    simp only [f, if_neg hz]
    exact Int.toNat_of_nonneg (hnonneg a z hz)
  have hfbound : ∀ a z, f a z ≤ k z := by
    intro a z
    by_cases hz : z ∈ H
    · simp [f, hz]
    · have hle : x a z ≤ (k z : ℤ) := by
        rw [← htotal z]
        exact Finset.single_le_sum (fun b _ => hnonneg b z hz) (Finset.mem_univ a)
      rw [← hfcast a z hz] at hle
      exact_mod_cast hle
  let F : BoundedAllocation (A := Fin n) k := fun a z => ⟨f a z, Nat.lt_succ_of_le (hfbound a z)⟩
  let ρ : Fin n → Fin t → Fin n := fun a z => integerResidue n hn (x a z)
  let trades : Fin n → Fin t → ℤ := fun a z => (x a z - ((ρ a z : ℕ) : ℤ)) / n
  have htrades : ∀ a z, (n : ℤ) * trades a z = x a z - ((ρ a z : ℕ) : ℤ) := by
    intro a z
    apply Int.mul_ediv_cancel'
    simpa only [ρ, integerResidue_cast] using (Int.dvd_self_sub_emod : (n : ℤ) ∣ x a z - x a z % n)
  have hassembled : assembled H f ρ trades = x := by
    funext a z
    by_cases hz : z ∈ H
    · simp only [assembled, if_pos hz, htrades]
      ring
    · simp only [assembled, if_neg hz, hfcast a z hz]
  refine ⟨F, ρ, ?_⟩
  change Phase D (normalizeRows D v H) H k f ρ
  refine ⟨?_, ?_, ?_, trades, ?_⟩
  · intro z hz
    apply Int.natCast_inj.mp
    rw [Nat.cast_sum]
    simpa only [hfcast _ z hz] using htotal z
  · intro z _
    have hd : (n : ℤ) ∣ ∑ a, (x a z - ((ρ a z : ℕ) : ℤ)) := by
      apply Finset.dvd_sum
      intro a _
      simpa only [ρ, integerResidue_cast] using (Int.dvd_self_sub_emod : (n : ℤ) ∣ x a z - x a z % n)
    rw [Finset.sum_sub_distrib, htotal z] at hd
    simpa only [neg_sub] using dvd_neg.mpr hd
  · intro a ha b
    have hh := hfield a b (Or.inr ha)
    rw [← hassembled, assembled_util, assembled_util] at hh
    simpa only [ha, Pi.zero_apply, mul_zero, fieldIntUtil, zero_mul, Finset.sum_const_zero, zero_add] using hh
  · intro a b hab
    have hh := hfield a b (Or.inl hab)
    rw [← hassembled, assembled_util, assembled_util] at hh
    rw [fieldIntUtil_sub]
    linarith

/-- Exact finite-phase description of the local signed test. -/
theorem local_signed_iff_finite_phases (hn : 0 < n) (v : Fin n → Fin t → RootField D)
    (H : Finset (Fin t)) (k : Fin t → ℕ) :
    LocalSignedFeasible (fun a z => embed D (normalizeRows D v H a z)) H k ↔
      ∃ F : BoundedAllocation (A := Fin n) k, ∃ ρ : Fin n → Fin t → Fin n,
        Phase D (normalizeRows D v H) H k (boundedAllocation F) ρ :=
  ⟨local_to_phase D hn v H k, by rintro ⟨F, ρ, h⟩; exact phase_to_local D v H k (boundedAllocation F) ρ h⟩

/-- Full local signed feasibility decision for algebraic valuations. -/
def decideLocalSigned (hn : 0 < n) (v : Fin n → Fin t → RootField D)
    (H : Finset (Fin t)) (k : Fin t → ℕ) :
    Decidable (LocalSignedFeasible (fun a z => embed D (v a z)) H k) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply decidable_of_iff
    (∃ F : BoundedAllocation (A := Fin n) k, ∃ ρ : Fin n → Fin t → Fin n,
      Phase D (normalizeRows D v H) H k (boundedAllocation F) ρ)
  exact (local_signed_iff_finite_phases D hn v H k).symm.trans (normalized_localFeasible_iff D v H k)

end EffectiveBasis
end FairInventories
