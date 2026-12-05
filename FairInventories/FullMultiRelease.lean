import FairInventories.FullMultiSetup
import FairInventories.FullMultiIncome
import FairInventories.FullProtectedStage
import FairInventories.FullGlobalRelease

namespace FairInventories.FullSupport

variable {A G : Type*} [Fintype A] [Nonempty A] [Fintype G]
    [DecidableEq A] [DecidableEq G]

abbrev ClassMember (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (C : MultiClass a c B k) :=
  {i : A // multiClassOf a c B k i = C}

structure MultiCorrections (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (p : G → ℝ) (U : MultiSetup a c B k p) where
  types : MultiClass a c B k → Finset G
  matrix : ∀ C, ClassMember a c B k C → G → ℝ
  error : MultiClass a c B k → G → ℝ
  types_eq : ∀ C, types C = correctionTypes (fun i : ClassMember a c B k C => a i)
    (fun i : ClassMember a c B k C => U.price i) (activeSet a c B.R k)
  matrix_eq : ∀ C, matrix C = correctionMatrix (fun i : ClassMember a c B k C => a i)
    (fun i : ClassMember a c B k C => U.price i) (activeSet a c B.R k)
  subset : ∀ C, types C ⊆ activeSet a c B.R k
  off : ∀ C i z, z ∉ types C → matrix C i z = 0
  formula : ∀ C i z, z ∈ types C → matrix C i z = a i z / U.price i - 1
  positive : ∀ C (i : ClassMember a c B k C) z, z ∈ types C → 0 < a i z
  error_bound : ∀ C i z, |matrix C i z| ≤ error C z
  error_sum : ∀ C, (∑ z, error C z) ≤ 1 / 64
  deviation_bound : ∀ C i, deviation (matrix C) i ≤ 1 / 64
  payment_off : ∀ C, U.pay C ∉ types C
  coin_off : ∀ C, c ∉ types C
  minimum_price : ∀ C (i : ClassMember a c B k C) z, z ∈ activeSet a c B.R k →
    0 < a i z → U.price i * (1 - deviation (matrix C) i) ≤ a i z
  support : ∀ C (i j : ClassMember a c B k C) z, z ∈ activeSet a c B.R k →
    (0 < a i z ↔ 0 < a j z)

set_option maxHeartbeats 800000 in
theorem exists_multi_corrections (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (p : G → ℝ) (U : MultiSetup a c B k p)
    (ht : 1 ≤ t) (hcard : Fintype.card G ≤ t) (hm : 0 < m)
    (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z) :
    Nonempty (MultiCorrections a c B k p U) := by
  classical
  let S := activeSet a c B.R k
  let types (C : MultiClass a c B k) := correctionTypes (fun i : ClassMember a c B k C => a i)
    (fun i : ClassMember a c B k C => U.price i) S
  let matrix (C : MultiClass a c B k) := correctionMatrix (fun i : ClassMember a c B k C => a i)
    (fun i : ClassMember a c B k C => U.price i) S
  let error (C : MultiClass a c B k) := matrixError (matrix C)
  have sameClass (C) (i j : ClassMember a c B k C) :
      multiClassOf a c B k i = multiClassOf a c B k j := i.property.trans j.property.symm
  have support (C) (i j : ClassMember a c B k C) (z : G) (hz : z ∈ S) :
      (0 < a i z ↔ 0 < a j z) := same_class_support (sameClass C i j) hz (ha i z) (ha j z)
  have errorSum (C) : (∑ z, error C z) ≤ 1 / 64 := by
    apply correctionMatrix_error_sum (fun i : ClassMember a c B k C => a i)
      (fun i : ClassMember a c B k C => U.price i) S ht hm hcard
      (fun i => (U.price_bounds i).1)
    · intro i j z hz
      exact same_class_bid_span (delta_pos ht hm) ha (sameClass C i j) hz
    · intro i j
      exact U.price_span i j (sameClass C i j)
    · intro i z hz hp
      exact U.cheap i z (Finset.mem_insert_of_mem hz) hp
    · exact support C
  have errorBound (C) (i : ClassMember a c B k C) (z : G) : |matrix C i z| ≤ error C z :=
    correctionMatrix_le_error (matrix C) i z
  refine ⟨{
    types := types, matrix := matrix, error := error
    types_eq := fun _ => rfl
    matrix_eq := fun _ => rfl
    subset := ?_, off := ?_, formula := ?_, positive := ?_
    error_bound := errorBound, error_sum := errorSum, deviation_bound := ?_
    payment_off := ?_, coin_off := ?_, minimum_price := ?_, support := support
  }⟩
  · intro C z hz; exact (Finset.mem_filter.mp hz).1
  · intro C i z hz; dsimp only [types] at hz; simp [matrix, correctionMatrix, hz]
  · intro C i z hz; dsimp only [types] at hz; simp [matrix, correctionMatrix, hz]
  · intro C i z hz
    obtain ⟨hzS,j,hj,_⟩ := Finset.mem_filter.mp hz
    exact (support C i j z hzS).mpr hj
  · intro C i
    exact (Finset.sum_le_sum (fun z _ => errorBound C i z)).trans (errorSum C)
  · intro C
    have heq : (fun i : ClassMember a c B k C => U.price i) = (fun i : ClassMember a c B k C => a i (U.pay C)) := by
      funext i
      rw [U.price_eq i, i.property]
    dsimp only [types]
    rw [heq]
    exact payment_not_correction _ _ _
  · intro C
    exact coin_not_correction (fun i : ClassMember a c B k C => a i)
      (fun i => U.price i) S c (fun i => hc i) (fun i => (U.price_bounds i).2)
  · intro C i z hz hp
    exact correctionMatrix_minimum_price (fun i : ClassMember a c B k C => a i)
      (fun i => U.price i) S (fun i => hm.trans_le (U.price_bounds i).1) i hz hp

noncomputable def MultiCorrections.globalMatrix {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    (D : MultiCorrections a c B k p U) (i : A) : G → ℝ :=
  D.matrix (multiClassOf a c B k i) ⟨i,rfl⟩

theorem MultiCorrections.globalMatrix_on {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    (D : MultiCorrections a c B k p U) (C : MultiClass a c B k) (i : ClassMember a c B k C) :
    D.globalMatrix i = D.matrix C i := by
  rcases i with ⟨i,hi⟩
  cases hi
  rfl

theorem MultiCorrections.global_off {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    (D : MultiCorrections a c B k p U) (i : A) (z : G)
    (hz : z ∉ D.types (multiClassOf a c B k i)) : D.globalMatrix i z = 0 :=
  D.off _ ⟨i,rfl⟩ z hz

theorem MultiCorrections.global_formula {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    (D : MultiCorrections a c B k p U) (i : A) (z : G)
    (hz : z ∈ D.types (multiClassOf a c B k i)) : D.globalMatrix i z = a i z/U.price i-1 :=
  D.formula _ ⟨i,rfl⟩ z hz

theorem MultiCorrections.global_deviation {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    (D : MultiCorrections a c B k p U) (i : A) : deviation D.globalMatrix i ≤ 1/64 :=
  D.deviation_bound _ ⟨i,rfl⟩

theorem MultiCorrections.global_minimum_price {a : A → G → ℝ} {c : G} {t : ℕ} {m P : ℝ}
    {B : BankProfile a t m P} {k : G → ℕ} {p : G → ℝ} {U : MultiSetup a c B k p}
    (D : MultiCorrections a c B k p U) (i : A) (z : G) (hz : z ∈ activeSet a c B.R k)
    (hp : 0 < a i z) : U.price i*(1-deviation D.globalMatrix i) ≤ a i z :=
  D.minimum_price _ ⟨i,rfl⟩ z hz hp

structure MultiRelease (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (p : G → ℝ) (U : MultiSetup a c B k p) where
  corrections : MultiCorrections a c B k p U
  protectedStage : ProtectedStage (corrections.matrix U.protectedClass)
    (fun i : ClassMember a c B k U.protectedClass => U.awards.income i)
    ⟨U.winner,U.winner_class⟩ (corrections.types U.protectedClass) m t
  release : GlobalRelease a U.price (multiClassOf a c B k) U.receiver c (activeSet a c B.R k)
    (multiClassSize a c B k U.protectedClass) m (delta t m) P
  release_formula : ∀ z, release.released z = (protectedStage.released z).toNat +
    if z = U.pay U.protectedClass then protectedStage.tail.toNat else 0
  release_cast : ∀ z, (release.released z : ℤ) = protectedStage.released z +
    if z = U.pay U.protectedClass then protectedStage.tail else 0
  income_bound : ∀ i, 0 ≤ U.awards.income i + release.income i ∧
    U.price i * (U.awards.income i + release.income i) ≤ residualBound t
  protected_off : ∀ i, multiClassOf a c B k i = U.protectedClass →
    release.purchases i = 0 ∧ release.face i = 0 ∧ release.income i = 0

set_option maxHeartbeats 800000 in
theorem exists_multi_release (a : A → G → ℝ) (c : G) {t : ℕ} {m P : ℝ}
    (B : BankProfile a t m P) (k : G → ℕ) (p : G → ℝ) (U : MultiSetup a c B k p)
    (ht : 1 ≤ t) (hcard : Fintype.card G ≤ t) (hm : 0 < m) (hm1 : m ≤ 1)
    (hc : ∀ i, a i c = 1) (ha : ∀ i z, 0 ≤ a i z) (hP : 1 ≤ P)
    (haP : ∀ i z, a i z ≤ P) : Nonempty (MultiRelease a c B k p U) := by
  classical
  obtain ⟨D⟩ := exists_multi_corrections a c B k p U ht hcard hm hc ha
  let C₀ := U.protectedClass
  let w : ClassMember a c B k C₀ := ⟨U.winner,U.winner_class⟩
  obtain ⟨stage⟩ := exists_protected_stage (D.matrix C₀)
    (fun i : ClassMember a c B k C₀ => U.price i)
    (fun i : ClassMember a c B k C₀ => U.awards.income i) w (D.types C₀) m t hm
    (fun i => (U.price_bounds i).1)
    (fun i => ⟨add_nonneg (U.awards.batch.income_nonneg i) (U.awards.common.income_nonneg i),
      U.income_bound i⟩) ht hcard (D.off C₀) (D.deviation_bound C₀)
  obtain ⟨R,hformula⟩ := exists_global_release a U.price (multiClassOf a c B k)
    (classOf_surjective a (activeSet a c B.R k) (delta t m) B.θ) C₀ U.receiver c (U.pay C₀)
    (activeSet a c B.R k) (D.types C₀) stage.released stage.tail m (delta t m) P
    U.receiver_size (U.pay_mem C₀) (D.subset C₀) (D.payment_off C₀)
    stage.released_bounds stage.released_off stage.tail_bounds hm
    (fun i _ => (U.price_bounds i).1) (delta_pos ht hm).le (by linarith) ha haP hc
    (fun i j hi hj z hz => same_class_support (hi.trans hj.symm) hz (ha i z) (ha j z))
    (fun i j hi hj z hz => same_class_bid_span (delta_pos ht hm) ha (hi.trans hj.symm) hz)
    (fun i j hi hj => U.price_span i j (hi.trans hj.symm))
  refine ⟨{
    corrections := D
    protectedStage := stage
    release := R
    release_formula := hformula
    release_cast := ?_
    income_bound := ?_
    protected_off := ?_
  }⟩
  · intro z
    rw [hformula]
    exact released_toNat_cast stage.released stage.tail (U.pay C₀) z
      (stage.released_bounds z).1 stage.tail_bounds.1
  · apply U.awards.total_income_bound c t m R.income
      (by simp [remainingInventory]) hcard ht hm1 (fun i => (R.income_bound i).1)
    intro i
    have hcr : (Fintype.card G : ℝ) ≤ t := by exact_mod_cast hcard
    have hd : 0 ≤ 1 + delta t m := by have := delta_pos ht hm; linarith
    exact (R.income_bound i).2.trans (mul_le_mul_of_nonneg_right hcr hd)
  · intro i hi
    exact R.off_class i (by intro hir; exact U.class_ne (hi.symm.trans hir))

end FairInventories.FullSupport
