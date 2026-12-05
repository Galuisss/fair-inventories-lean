import FairInventories.MixedGeneral
import FairInventories.ExplicitTests
import FairInventories.NormalizationInvariants

namespace FairInventories

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A]

theorem physical_unit_on_failing_slice (v : A → G → ℝ)
    (hv : ∀ a z, 0 ≤ v a z) (live : ∀ z, ∃ a, 0 < v a z)
    (k : ℕ → G → ℕ) (J : Set G) (hne : J.Nonempty) (hs : OnSlice k J)
    (hfail : ∀ n, ¬ FeasibleEFX v (k n)) : ∃ g ∈ J, PhysicalUnit v J g :=
  localization_of_mixed_sufficiency v hv live (mixed_type_sufficient v hv) k J hne hs hfail

namespace UnitTests

theorem singleton_finite_criterion [DecidableEq G]
    (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z)
    (live : ∀ z, ∃ a, 0 < v a z) (c : G) (hc : ∀ a, 0 < v a c) :
    ∃ D, OutsideBound v c D ∧
      (Sufficient (FeasibleEFX v) {c} ↔ ∀ g, Divides v g c → Pass v D g) := by
  obtain ⟨D, hD⟩ := exists_outside_bound v hv live (mixed_type_sufficient v hv) c
  exact ⟨D, hD, singleton_test_iff v hv c hc D hD (physical_unit_on_failing_slice v hv live)⟩

theorem prescribed_set_singleton_criterion [DecidableEq G]
    (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z) (live : ∀ z, ∃ a, 0 < v a z)
    (H : Finset G) (hne : H.Nonempty) :
    Sufficient (FeasibleEFX v) H ↔
      ∀ g, (∀ a, 0 < v a g) → (∀ z ∈ H, Divides v g z) →
        Sufficient (FeasibleEFX v) {g} :=
  prescribed_set_iff v hv live (mixed_type_sufficient v hv) H hne

theorem prescribed_set_finite_criterion [DecidableEq G]
    (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z) (live : ∀ z, ∃ a, 0 < v a z)
    (D : ℕ) (hD : ∀ c, OutsideBound v c D)
    (H : Finset G) (hne : H.Nonempty) :
    Sufficient (FeasibleEFX v) H ↔
      ∀ g, (∀ a, 0 < v a g) → (∀ z ∈ H, Divides v g z) → Pass v D g := by
  rw [prescribed_set_singleton_criterion v hv live H hne]
  constructor
  · intro hs g hg hdiv
    exact passes_of_sufficient v hv g g hg (div_refl v g) (hs g hg hdiv) D
  · intro tests g hg hdiv
    rw [singleton_test_iff v hv g hg D (hD g) (physical_unit_on_failing_slice v hv live)]
    intro u hu
    apply tests u _ (fun z hz => hu.trans (hdiv z hz))
    intro a
    obtain ⟨m, hm, he⟩ := hu
    have hp := hg a
    rw [he a] at hp
    exact pos_of_mul_pos_right hp (Nat.cast_nonneg m)

theorem sufficient_divisor [DecidableEq G]
    (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z) (live : ∀ z, ∃ a, 0 < v a z)
    (c g : G) (hc : ∀ a, 0 < v a c) (hdiv : Divides v g c)
    (hs : Sufficient (FeasibleEFX v) {c}) : Sufficient (FeasibleEFX v) {g} := by
  have hg (a : A) : 0 < v a g := by
    obtain ⟨m, hm, he⟩ := hdiv
    have hp := hc a
    rw [he a] at hp
    exact pos_of_mul_pos_right hp (Nat.cast_nonneg m)
  obtain ⟨D, hD, htest⟩ := singleton_finite_criterion v hv live g hg
  apply htest.mpr
  intro u hu
  exact passes_of_sufficient v hv c u hc (hu.trans hdiv) hs D

theorem divides_iff_denominations_dvd
    (v : A → G → ℝ) (w : A → ℝ) (d : G → ℕ) (hw : ∃ i, w i ≠ 0)
    (hprice : ∀ i z, v i z = d z * w i) (g z : G) (hz : 0 < d z) :
    Divides v g z ↔ d g ∣ d z := by
  obtain ⟨i, hi⟩ := hw
  constructor
  · rintro ⟨m, hm, he⟩
    have hh := he i
    rw [hprice, hprice] at hh
    have hd : (d z : ℝ) = (d g * m : ℕ) := by
      apply mul_right_cancel₀ hi
      push_cast
      nlinarith only [hh]
    exact ⟨m, by exact_mod_cast hd⟩
  · rintro ⟨m, hm⟩
    have hmp : 0 < m := by
      by_contra hn
      have hm0 : m = 0 := by omega
      simp [hm0] at hm
      omega
    refine ⟨m, hmp, ?_⟩
    intro a
    rw [hprice, hprice, hm]
    push_cast
    ring

theorem divides_selected_iff_gcd
    (v : A → G → ℝ) (w : A → ℝ) (d : G → ℕ) (hw : ∃ i, w i ≠ 0)
    (hprice : ∀ i z, v i z = d z * w i)
    (H : Finset G) (hpos : ∀ z ∈ H, 0 < d z) (g : G) :
    (∀ z ∈ H, Divides v g z) ↔ d g ∣ H.gcd d := by
  rw [Finset.dvd_gcd_iff]
  constructor <;> intro h z hz
  · exact (divides_iff_denominations_dvd v w d hw hprice g z (hpos z hz)).mp (h z hz)
  · exact (divides_iff_denominations_dvd v w d hw hprice g z (hpos z hz)).mpr (h z hz)

end UnitTests

namespace FixedType

open UnitTests

theorem explicit_singleton_finite_criterion [DecidableEq A] [DecidableEq G]
    (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z) (hv1 : ∀ a z, v a z ≤ 1)
    (live : ∀ z, ∃ a, 0 < v a z) (hn : 2 ≤ Fintype.card A)
    (η σ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hp : ∀ a z, 0 < v a z → η ≤ v a z)
    (c : G) (a : A) (hc : ∀ i, 0 < v i c) (hsep : MixedSeparated v c σ)
    (u w : G → ℤ) (htrade : ∀ z, OnRay v c z → ¬ Commensurate v c z →
      let β := (u z : ℝ) + w z * inUnits v c a z
      0 < β ∧ β < η / (2 * Fintype.card A)) :
    let D := box v c a (R (Fintype.card A) (mixedB η) σ) η u w
    OutsideBound v c D ∧
      (Sufficient (FeasibleEFX v) {c} ↔ ∀ g, Divides v g c → Pass v D g) := by
  intro D
  have hD := explicit_outside_bound v hv hv1 live hn η σ hη hη1 hσ hσ1 hp c a hc hsep
    (physical_unit_on_failing_slice v hv live) u w htrade
  exact ⟨hD, singleton_test_iff v hv c hc D hD (physical_unit_on_failing_slice v hv live)⟩

end FixedType
end FairInventories
