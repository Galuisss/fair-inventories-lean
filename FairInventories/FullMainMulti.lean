import FairInventories.FullMultiCross
import FairInventories.FullMultiLocalFairness
import FairInventories.FullMultiStock
import FairInventories.FullIgnoredPool
import FairInventories.FullSingleProfile

namespace FairInventories.FullSupport

open StableEF
variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G] [DecidableEq A] [DecidableEq G]

set_option maxHeartbeats 2000000 in
/-- The many-class construction, at the paper's actual explicit coin budget. -/
theorem feasibleEFX_multi_profile (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (p : G → ℝ)
    (ht : 1 ≤ t) (hcard : Fintype.card G ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) (hP : 1 ≤ P)
    (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    (hmin : ∀ i z, 0 < a i z → m ≤ a i z)
    (hp : ∀ z, 0 ≤ p z) (hamax : ∀ i z, a i z ≤ p z) (hmax : ∀ z, ∃ i, a i z = p z)
    (hPmax : ∀ z, p z ≤ P)
    (hqualify : ∀ z, (¬∀ i j, a i z = a j z) → ∃ i, 1 ≤ a i z)
    (hmany : ∃ i j, multiClassOf a c B k i ≠ multiClassOf a c B k j)
    (hstock : budget (Fintype.card A) t m P c B.R B.K p ≤ k c) : FeasibleEFX a k := by
  classical
  obtain ⟨U⟩ := exists_multi_setup a c B k p ht hcard hm hc ha hmin hp hamax hmax hqualify hmany
  obtain ⟨R⟩ := exists_multi_release a c B k p U ht hcard hm hm1 hc ha hP
    (fun i z => (hamax i z).trans (hPmax z))
  have hzero (z : G) (hz : ∀ i, a i z = 0) : p z = 0 := by
    obtain ⟨i, hi⟩ := hmax z
    exact hi.symm.trans (hz i)
  have hrelease (i : A) : 0 ≤ R.release.face i ∧ (R.release.face i : ℝ) ≤ t * P := by
    refine ⟨(R.release.face_bound i).1, (R.release.face_bound i).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
  obtain ⟨F⟩ := exists_multi_cash a c B k p U R.income R.release.face R.shift ht hm ha hp
    hzero hamax R.income_bound hrelease R.shift_bounds hstock
  obtain ⟨S⟩ := exists_multi_stages R F ht hcard hm
  have hfair : EFX a S.allocation := by
    intro i j z hz
    rw [S.allocation_util hm hc ha i j, S.allocation_util hm hc ha i i]
    have hpos : 0 < multiSettledBundle R F S j z := by
      change 0 < S.signedBundle j z
      rw [← S.allocation_cast hm hc ha j z]
      exact_mod_cast hz
    by_cases hij : multiClassOf a c B k i = multiClassOf a c B k j
    · exact multi_local_efx a c B k p U R F S ht hm hc ha i j hij z hpos
    · have he := S.cross_fairness R F ht hcard hm hm1 hc ha i j hij 0
        (by simp) (by simp) (by simp)
      simp only [util_zero, add_zero] at he
      linarith [ha i z]
  let I : Set A := {i | multiClassOf a c B k i = U.receiver}
  have hne : I.Nonempty := classOf_surjective a (activeSet a c B.R k) (delta t m) B.θ U.receiver
  have hignored (i : A) (hi : i ∈ I) (z : G) (hz : 0 < R.release.ignored z) : a i z = 0 :=
    R.release.ignored_zero i hi z hz
  have hignoreCount (z : G) : R.release.ignored z ≤ Fintype.card A := by
    have hs := R.release.ignored_small z
    have hsub : multiClassSize a c B k U.protectedClass ≤ Fintype.card A :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    omega
  have hignoreOff (z : G) (hz : z ∉ activeSet a c B.R k) : R.release.ignored z = 0 := by
    by_contra hn
    exact hz (R.release.ignored_support z (Nat.pos_of_ne_zero hn))
  have hcross (i : A) (hi : i ∉ I) (j : A) (hj : j ∈ I) :
      util (a i) (S.allocation j + R.release.ignored) ≤ util (a i) (S.allocation i) := by
    have hneq : multiClassOf a c B k i ≠ multiClassOf a c B k j := by
      intro he
      exact hi (he.trans hj)
    rw [util_add, S.allocation_util hm hc ha i j, S.allocation_util hm hc ha i i]
    exact (S.cross_fairness R F ht hcard hm hm1 hc ha i j hneq R.release.ignored
      (fun z _ => hignoreCount z) hignoreOff (R.release.ignored_zero j hj)).le
  have hfinal := feasibleEFX_add_ignored_pool a ha S.allocation
    (fun z => k z - R.release.ignored z) R.release.ignored I hne
    (S.allocation_complete hm hc ha) hfair hignored hcross
  have hstockEq : (fun z => k z - R.release.ignored z) + R.release.ignored = k := by
    funext z
    have hz := S.allocation_stock hm hc ha z
    change k z - R.release.ignored z + R.release.ignored z = k z
    omega
  simpa only [hstockEq] using hfinal

/-- The complete full-support profile theorem, including its single-class branch. -/
theorem feasibleEFX_profile (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (p : G → ℝ)
    (ht : 1 ≤ t) (hcard : Fintype.card G ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) (hP : 1 ≤ P)
    (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z)
    (hmin : ∀ i z, 0 < a i z → m ≤ a i z)
    (hp : ∀ z, 0 ≤ p z) (hamax : ∀ i z, a i z ≤ p z) (hmax : ∀ z, ∃ i, a i z = p z)
    (hPmax : ∀ z, p z ≤ P)
    (hqualify : ∀ z, (¬∀ i j, a i z = a j z) → ∃ i, 1 ≤ a i z)
    (hstock : budget (Fintype.card A) t m P c B.R B.K p ≤ k c) : FeasibleEFX a k := by
  classical
  by_cases hone : ∀ i j, multiClassOf a c B k i = multiClassOf a c B k j
  · exact feasibleEFX_single_profile a c B k p ht hcard hm hc ha hmin hp hamax hmax hqualify hone hstock
  · have hmany : ∃ i j, multiClassOf a c B k i ≠ multiClassOf a c B k j := by
      push Not at hone
      exact hone
    exact feasibleEFX_multi_profile a c B k p ht hcard hm hm1 hP hc ha hmin hp hamax hmax
      hPmax hqualify hmany hstock

end FairInventories.FullSupport
