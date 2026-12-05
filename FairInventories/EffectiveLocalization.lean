import FairInventories.UnitTests
import FairInventories.EffectiveAllocation

namespace FairInventories

open RichCriterion UnitTests StableEF

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A]

private theorem signed_rescale {c : A → ℝ} (hc : ∀ i, 0 < c i) {v : A → G → ℝ}
    {J : Set G} {F : G → ℕ} {r : G → Fin (Fintype.card A)} {x : A → G → ℤ}
    (h : SignedCertificate (fun i z => c i * v i z) J F r x) : SignedCertificate v J F r x := by
  obtain ⟨he,hs⟩ := h
  refine ⟨?_,hs⟩
  intro a b z hz
  have hh := he a b z hz
  simpa only [intUtil,mul_assoc,← Finset.mul_sum,← mul_sub,mul_le_mul_iff_right₀ (hc a)] using hh

theorem certificates_of_incommensurate (v : A → G → ℝ) (hv : ∀ a z, 0 ≤ v a z)
    (live : ∀ z, ∃ a, 0 < v a z) (J : Finset G) (hfull : ∀ a z, z ∈ J → 0 < v a z)
    {z₀ z₁ : G} (hz₀ : z₀ ∈ J) (hz₁ : z₁ ∈ J) (hinc : ¬ Commensurate v z₀ z₁)
    (F : G → ℕ) (r : G → Fin (Fintype.card A)) : ∃ x, NatCertificate v J F r x := by
  classical
  let : Nonempty G := ⟨z₀⟩
  have hn (a : A) : ¬ Ignores (v a) J := fun h => (hfull a _ hz₀).ne' (h z₀ hz₀)
  let v' := normalized J v
  let f := classOf J v
  have hscale (a : A) : 0 < scale J (v a) := inv_pos.mpr (Real.sqrt_pos.mpr (norm_sq_pos (hn a)))
  have hv' (a z) : 0 ≤ v' a z := mul_nonneg (hscale a).le (hv a z)
  have hf' (a z) (hz : z ∈ J) : 0 < v' a z := mul_pos (hscale a) (hfull a z hz)
  have gr : ProjectedGroups v' J f (fun j => j.val) := normalized_groups v hv J hn
  suffices h : ∃ x, SignedCertificate v' J F r x by
    obtain ⟨x,hx⟩ := h
    exact signed_to_natural v J F r (signed_rescale hscale hx)
  by_cases hsplit : ∃ a b, f a ≠ f b
  · obtain ⟨a,b,hab⟩ := hsplit
    exact gr.separated_full_certificates hv' ⟨z₀,hz₀⟩ hf' F a b hab r
  · push Not at hsplit
    have winner (z : G) : ∃ a, ∀ i, v' i z ≤ v' a z := by
      obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun a => v' a z) Finset.univ_nonempty
      exact ⟨a,fun i => ha i (Finset.mem_univ _)⟩
    choose w hw using winner
    let p (z : G) := v' (w z) z
    have hp (z) : 0 < p z := by
      obtain ⟨i,hi⟩ := live z; exact (mul_pos (hscale i) hi).trans_le (hw _ _)
    have he (a z) (hz : z ∈ J) : v' a z = p z :=
      (gr.agree a z hz).trans ((congrArg (fun j => j.val z) (hsplit a (w z))).trans (gr.agree _ z hz).symm)
    rcases dense_or_integer_prices p J ⟨z₀,hz₀⟩ (fun z _ => hp z) with h | ⟨c,m,hc,hm,_⟩
    · exact dense_price_certificates v' J F p hp he (fun i z => hw z i) (fun z => ⟨w z,rfl⟩) h r
    · exfalso; apply hinc
      obtain ⟨h₀,hm₀⟩ := hm _ hz₀
      obtain ⟨h₁,hm₁⟩ := hm _ hz₁
      refine ⟨(m z₀).toNat,by omega,(m z₁).toNat,by omega,?_⟩
      intro a
      have scale₀ := he a z₀ hz₀
      have scale₁ := he a z₁ hz₁
      change scale J (v a) * v a z₀ = _ at scale₀
      change scale J (v a) * v a z₁ = _ at scale₁
      have c₀ : ((m z₀).toNat : ℝ) = (m z₀ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h₀.le
      have c₁ : ((m z₁).toNat : ℝ) = (m z₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h₁.le
      rw [c₀,c₁]; apply mul_left_cancel₀ (hscale a).ne'
      rw [mul_left_comm _ _ (v a z₁),mul_left_comm _ _ (v a z₀),scale₀,scale₁,← hm₀,← hm₁]
      ring

namespace Effective

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def Check (v : A → G → K) (J : Finset G) (F : G → ℕ) (r : G → Fin (Fintype.card A))
    (x : A → G → ℕ) : Prop :=
  (∀ a b z, 0 < x b z ∨ z ∈ J →
    EffectiveBasis.fieldUtil (v a) (x b) - v a z ≤ EffectiveBasis.fieldUtil (v a) (x a)) ∧
  (∀ z ∈ J, (∑ a,x a z) % Fintype.card A = r z) ∧ ∀ z ∉ J, ∑ a,x a z = F z

private instance [DecidableEq G] (v : A → G → K) (J : Finset G) (F : G → ℕ) (r : G → Fin (Fintype.card A))
    (x : A → G → ℕ) : Decidable (Check v J F r x) := by unfold Check; infer_instance

private theorem check_iff (e : K →+* ℝ) (he : StrictMono e) (v : A → G → K) (J : Finset G)
    (F : G → ℕ) (r : G → Fin (Fintype.card A)) (x : A → G → ℕ) :
    Check v J F r x ↔ NatCertificate (fun i z => e (v i z)) J F r x := by
  classical
  unfold Check NatCertificate Robust
  apply and_congr_left'
  have hh (a b) : util (fun z => e (v a z)) (x b) = e (EffectiveBasis.fieldUtil (v a) (x b)) :=
    (EffectiveBasis.map_fieldUtil e (v a) (x b)).symm
  simp only [hh,← map_sub,he.le_iff_le, Finset.mem_coe]

/-- Search for the finitely many robust residue allocations by exact field
comparisons. The termination proof consists of the structural existence results. -/
@[macro_inline] def certificateBound [DecidableEq G] [Encodable (A → G → ℕ)] (e : K →+* ℝ) (he : StrictMono e)
    (v : A → G → K) (J : Finset G) (F : G → ℕ)
    (h : ∀ r, ∃ x, NatCertificate (fun i z => e (v i z)) J F r x) : ℕ :=
  let X (r : G → Fin (Fintype.card A)) := Encodable.choose
    (show ∃ x, Check v J F r x from (h r).imp fun x hx => (check_iff e he _ _ _ _ x).mpr hx)
  ∑ r, ∑ z, ∑ a, X r a z

theorem certificateBound_spec [DecidableEq G] [Encodable (A → G → ℕ)] (e : K →+* ℝ) (he : StrictMono e)
    (v : A → G → K) (J : Finset G) (F : G → ℕ)
    (h : ∀ r, ∃ x, NatCertificate (fun i z => e (v i z)) J F r x) (k : G → ℕ)
    (hk : ∀ z ∈ J, certificateBound e he v J F h ≤ k z) (ho : ∀ z ∉ J, k z = F z) :
    FeasibleEFX (fun i z => e (v i z)) k := by
  let ex (r : G → Fin (Fintype.card A)) : ∃ x, Check v J F r x :=
    (h r).imp fun x hx => (check_iff e he _ _ _ _ x).mpr hx
  let X (r : G → Fin (Fintype.card A)) := Encodable.choose (ex r)
  have hX (r) : NatCertificate (fun i z => e (v i z)) J F r (X r) :=
    (check_iff e he v J F r (X r)).mp (Encodable.choose_spec (ex r))
  exact robust_inventory_bound _ _ _ X (fun r => (hX r).1) (fun r => (hX r).2.1)
    (fun r => (hX r).2.2) k hk ho

end Effective
end FairInventories
