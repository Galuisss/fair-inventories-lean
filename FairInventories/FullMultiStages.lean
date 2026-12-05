import FairInventories.FullMultiRelease
import FairInventories.FullMultiCash
import FairInventories.FullGlobalStages
import FairInventories.FullCrossLedger

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G]
    [DecidableEq A] [DecidableEq G]

noncomputable def MultiRelease.shift {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    (R : MultiRelease a c B k p U) (C : MultiClass a c B k) : ℤ :=
  if C = U.protectedClass then R.protectedStage.shift else 0

noncomputable def MultiRelease.tail {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    (R : MultiRelease a c B k p U) (C : MultiClass a c B k) : ℤ :=
  if C = U.protectedClass then R.protectedStage.tail else 0

noncomputable def MultiRelease.income {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    (R : MultiRelease a c B k p U) : A → ℝ := U.awards.income + R.release.income

abbrev MultiStages {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    (R : MultiRelease a c B k p U)
    (F : MultiCash a c B k p U R.income R.release.face R.shift) :=
  GlobalStages (multiClassOf a c B k) U.protectedClass U.price R.income
    R.corrections.globalMatrix R.corrections.types F.accounts.isUpper
    ⟨U.winner, U.winner_class⟩ R.protectedStage.released R.shift R.tail m t

noncomputable def multiSettledBundle {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    (R : MultiRelease a c B k p U)
    (F : MultiCash a c B k p U R.income R.release.face R.shift)
    (S : MultiStages R F) : A → G → ℤ :=
  globalSettledBundle (inventoryBase a c B.R k (activeSet a c B.R k) t m B.θ B.u)
    (fun i => U.awards.bundle i + R.release.purchases i) c
    (fun i => U.pay (multiClassOf a c B k i)) F.accounts.X
    (fun i => F.charge (multiClassOf a c B k i)) (reserve t m)
    (fun i => R.shift (multiClassOf a c B k i)) F.accounts.level
    (fun i => U.awards.face i + R.release.face i) S.q S.trade

set_option maxHeartbeats 800000 in
theorem exists_multi_stages {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    (R : MultiRelease a c B k p U)
    (F : MultiCash a c B k p U R.income R.release.face R.shift)
    (ht : 1 ≤ t) (hcard : Fintype.card G ≤ t) (hm : 0 < m) :
    Nonempty (MultiStages R F) := by
  classical
  have hδm : delta t m ≤ m := delta_le_m ht hm
  have hclose (i j : A) (hij : multiClassOf a c B k i = multiClassOf a c B k j) :
      U.price i ≤ 2 * U.price j := by
    have hd := (abs_le.mp (U.price_span i j hij)).2
    linarith [(U.price_bounds j).1]
  have hD : (fun i : ClassMember a c B k U.protectedClass => R.corrections.globalMatrix i) =
      R.corrections.matrix U.protectedClass := by
    funext i
    exact R.corrections.globalMatrix_on _ i
  let hP := R.protectedStage.castMatrix hD.symm
  suffices hh : Nonempty (GlobalStages (multiClassOf a c B k) U.protectedClass U.price R.income
      R.corrections.globalMatrix R.corrections.types F.accounts.isUpper
      ⟨U.winner, U.winner_class⟩ hP.released
      (fun C => if C = U.protectedClass then hP.shift else 0)
      (fun C => if C = U.protectedClass then hP.tail else 0) m t) by
    change Nonempty (GlobalStages _ _ _ _ _ _ _ _ _
      (fun C => if C = U.protectedClass then R.protectedStage.shift else 0)
      (fun C => if C = U.protectedClass then R.protectedStage.tail else 0) m t)
    simpa only [hP, ProtectedStage.castMatrix_released, ProtectedStage.castMatrix_shift,
      ProtectedStage.castMatrix_tail] using hh
  apply exists_global_stages (multiClassOf a c B k)
    (classOf_surjective a (activeSet a c B.R k) (delta t m) B.θ)
    U.protectedClass U.price R.income U.awards.income R.corrections.globalMatrix
    R.corrections.types F.accounts.isUpper ⟨U.winner, U.winner_class⟩ m t hP hm
    U.price_bounds hclose R.income_bound
  · intro i hi
    simp only [MultiRelease.income, Pi.add_apply, (R.protected_off i hi).2.2, add_zero]
  · exact hcard
  · intro i j hij hi hu hv
    exact F.accounts.upper_order i j hij hi hu hv
  · intro i j hi hj
    have hl := F.accounts.protected_level i j hi hj
    rw [F.accounts.level_eq i, F.accounts.level_eq j] at hl
    simp only [CashAccounts.isUpper]
    split_ifs at hl with hui huj huj <;> simp_all
  · exact R.corrections.global_off
  · exact R.corrections.global_deviation

end FairInventories.FullSupport
