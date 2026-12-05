import FairInventories.Robust
import FairInventories.StableLattice

namespace FairInventories

open StableEF

variable {A G : Type*} [Fintype A] [Fintype G]

/-- On growing coordinates, even an absent good is tested as a future deletion. -/
def SignedRobust (v : A → G → ℝ) (J : Set G) (x : A → G → ℤ) : Prop :=
  ∀ a b z, 0 < x b z ∨ z ∈ J → intUtil (v a) (x b) - v a z ≤ intUtil (v a) (x a)

def SignedCertificate (v : A → G → ℝ) (J : Set G) (F : G → ℕ)
    (r : G → Fin (Fintype.card A)) (x : A → G → ℤ) : Prop :=
  SignedRobust v J x ∧ (∀ a z, z ∉ J → 0 ≤ x a z) ∧
    (∀ z ∈ J, (∑ a, x a z) ≡ (r z : ℕ) [ZMOD (Fintype.card A : ℤ)]) ∧
    ∀ z ∉ J, ∑ a, x a z = F z

def NatCertificate (v : A → G → ℝ) (J : Set G) (F : G → ℕ)
    (r : G → Fin (Fintype.card A)) (x : A → G → ℕ) : Prop :=
  Robust v J x ∧ (∀ z ∈ J, (∑ a, x a z) % Fintype.card A = r z) ∧
      ∀ z ∉ J, ∑ a, x a z = F z

theorem signed_to_natural (v : A → G → ℝ) (J : Set G) (F : G → ℕ)
    (r : G → Fin (Fintype.card A)) {x : A → G → ℤ} (cert : SignedCertificate v J F r x) :
    ∃ y, NatCertificate v J F r y := by
  classical
  obtain ⟨he,hn,hr,hF⟩ := cert
  let s (z : G) : ℤ := if z ∈ J then ∑ a, ↑(-x a z).toNat else 0
  have hpos (i z) : 0 ≤ x i z + s z := by
    by_cases hz : z ∈ J
    · have hh := Finset.single_le_sum (s := Finset.univ) (f := fun a => (-x a z).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hh' : ((-x i z).toNat : ℤ) ≤ s z := by simpa [s,hz] using (Int.ofNat_le.mpr hh)
      omega
    · simpa [s,hz] using hn i z hz
  let y (i : A) (z : G) := (x i z + s z).toNat
  have hy (i z) : (y i z : ℤ) = x i z + s z := Int.toNat_of_nonneg (hpos i z)
  have hval (a b : A) : util (v a) (y b) = intUtil (v a) (x b) + intUtil (v a) s := by
    rw [← intUtil_natCast, ← intUtil_add]
    exact congrArg _ (funext fun z => hy b z)
  have hsum z : ((∑ a, y a z : ℕ) : ℤ) = (∑ a, x a z) + Fintype.card A * s z := by
    simp [Nat.cast_sum,hy,Finset.sum_add_distrib]
  refine ⟨y, ?_, ?_, ?_⟩
  · intro a b z hz
    rw [hval,hval]
    have old : 0 < x b z ∨ z ∈ J := by
      by_cases hh : z ∈ J
      · exact Or.inr hh
      · left
        have h₁ := hz.resolve_right hh
        have h₂ := hy b z
        simp only [s,ite_eq_right hh,add_zero] at h₂
        omega
    linarith [he a b z old]
  · intro z hz
    have hm : ((∑ a, y a z : ℕ) : ℤ) ≡ (r z : ℕ) [ZMOD (Fintype.card A : ℤ)] := by
      rw [hsum]
      exact (Int.modEq_iff_dvd.mpr (show (Fintype.card A : ℤ) ∣
        (∑ a, x a z) - ((∑ a, x a z) + Fintype.card A * s z) by
        refine ⟨-s z,?_⟩; ring)).trans (hr z hz)
    have hh : (∑ a, y a z : ℕ) ≡ (r z : ℕ) [MOD Fintype.card A] := by exact_mod_cast hm
    exact Eq.trans hh (Nat.mod_eq_of_lt (r z).isLt)
  · intro z hz
    exact_mod_cast (by simpa [s,hz,hF z hz] using hsum z :
      ((∑ a, y a z : ℕ) : ℤ) = (F z : ℤ))

theorem eventual_efx_of_signed [Nonempty A] (v : A → G → ℝ) (J : Set G) (F : G → ℕ)
    (cert : ∀ r : G → Fin (Fintype.card A), ∃ x, SignedCertificate v J F r x) :
    ∃ M : ℕ, ∀ k, (∀ z ∈ J, M ≤ k z) → (∀ z ∉ J, k z = F z) → FeasibleEFX v k := by
  apply eventual_efx_on_slice
  intro r; obtain ⟨x,hx⟩ := cert r
  exact signed_to_natural v J F r hx

end FairInventories
