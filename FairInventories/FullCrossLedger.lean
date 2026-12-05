import FairInventories.FullClassLedger
import FairInventories.FullCoinRounding
import FairInventories.FullLedger
import FairInventories.FullGlobalRelease
import FairInventories.FullMultiAwards

namespace FairInventories.FullSupport

open StableEF
variable {A G : Type*} [Fintype G] [DecidableEq G]

theorem settledBundle_observer_value (v : G → ℝ) (M : G → ℕ)
    (B pool : A → G → ℕ) (c b : G) (X charge H shift : ℤ)
    (level face q : A → ℤ) (trade : A → G → ℤ)
    (hc : v c = 1) (j : A) :
    intUtil v (settledBundle M B pool c b X charge H shift level face q trade j) =
      util v M + util v (B j) + util v (pool j) +
      (X + level j - face j - charge : ℤ) + v b * (q j - H + shift : ℤ) +
      ∑ z, (v z - v b) * (trade j z : ℝ) := by
  unfold settledBundle
  simp only [intUtil_sub, intUtil_add, intUtil_natCast, intUtil_single, hc, one_mul,
    Int.cast_add, Int.cast_sub, Int.cast_sum]
  simp only [intUtil, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem settledBundle_external_upper (v : G → ℝ) (M : G → ℕ)
    (B : A → G → ℕ) (c b : G) (X charge H shift : ℤ)
    (level face q : A → ℤ) (trade : A → G → ℤ)
    (h α : A → ℝ) (j : A) (mean ξ D E P T : ℝ)
    (hc : v c = 1)
    (hξ : ξ = (q j : ℝ) - H - mean + α j)
    (hcharge : |h j * (mean + shift) - charge| ≤ D)
    (hround : |ξ| * |h j| ≤ 4)
    (haward : util v (B j) - face j - h j * α j ≤ E)
    (hpayment : |(v b - h j) * ((q j - H + shift : ℤ) : ℝ)| ≤ P)
    (htrade : |∑ z, (v z - v b) * (trade j z : ℝ)| ≤ T) :
    intUtil v (settledBundle M B 0 c b X charge H shift level face q trade j) ≤
      util v M + X + level j + (E + D + 4 + P + T) := by
  have hc' := cash_ledger_error (X := (X : ℝ)) (level := (level j : ℝ))
    (charge := (charge : ℝ)) (h := h j) (α := α j) (q := (q j : ℝ))
    (H := (H : ℝ)) (mean := mean) (k := (shift : ℝ)) (ξ := ξ) (D := D)
    hξ hcharge hround
  have hb := (abs_le.mp hc').2
  have hp := (abs_le.mp hpayment).2
  have ht := (abs_le.mp htrade).2
  rw [settledBundle_observer_value v M B 0 c b X charge H shift level face q trade hc]
  simp only [Pi.zero_apply, util_zero, add_zero]
  push_cast at hp ⊢
  nlinarith only [hb, haward, hp, ht]

theorem settledBundle_owner_lower (v : G → ℝ) (M : G → ℕ)
    (B : A → G → ℕ) (c b : G) (X charge H shift : ℤ)
    (level face q : A → ℤ) (trade : A → G → ℤ)
    (h α : A → ℝ) (j : A) (mean ξ D T : ℝ)
    (hc : v c = 1) (hb : v b = h j)
    (hξ : ξ = (q j : ℝ) - H - mean + α j)
    (hcharge : |h j * (mean + shift) - charge| ≤ D)
    (hround : |ξ| * |h j| ≤ 4)
    (haward : 0 ≤ util v (B j) - face j - h j * α j)
    (htrade : |∑ z, (v z - v b) * (trade j z : ℝ)| ≤ T) :
    util v M + X + level j - (D + 4 + T) ≤
      intUtil v (settledBundle M B 0 c b X charge H shift level face q trade j) := by
  have hc' := cash_ledger_error (X := (X : ℝ)) (level := (level j : ℝ))
    (charge := (charge : ℝ)) (h := h j) (α := α j) (q := (q j : ℝ))
    (H := (H : ℝ)) (mean := mean) (k := (shift : ℝ)) (ξ := ξ) (D := D)
    hξ hcharge hround
  have hcL := (abs_le.mp hc').1
  have ht := (abs_le.mp htrade).1
  rw [hb] at ht
  rw [settledBundle_observer_value v M B 0 c b X charge H shift level face q trade hc]
  simp only [Pi.zero_apply, util_zero, add_zero]
  rw [hb]
  push_cast
  nlinarith only [hcL, haward, ht]

theorem strict_cross_of_ledger_bounds {own other baseOwn baseOther X ui uj E D P T D₀ T₀ : ℝ}
    (hu : uj - ui ≤ 1)
    (hown : baseOwn + X + ui - (D₀ + 4 + T₀) ≤ own)
    (hother : other ≤ baseOther + X + uj + (E + D + 4 + P + T))
    (hmargin : E + D + D₀ + 9 + P + T + T₀ < baseOwn - baseOther) :
    other < own := by linarith

noncomputable def globalSettledBundle (base B : A → G → ℕ) (c : G) (pay : A → G)
    (X : ℤ) (charge : A → ℤ) (H : ℤ) (shift level face q : A → ℤ)
    (trade : A → G → ℤ) (i : A) : G → ℤ :=
  settledBundle (base i) B 0 c (pay i) X (charge i) H (shift i) level face q trade i

noncomputable def globalPaymentQuantity (H : ℤ) (shift q : A → ℤ) (j : A) : ℝ :=
  (q j - H + shift j : ℤ)

noncomputable def globalLedgerT (X : ℤ) (charge : A → ℤ) (H : ℤ)
    (shift level q : A → ℤ) (h α : A → ℝ) (j : A) : ℝ :=
  X + level j - charge j + h j * (α j + globalPaymentQuantity H shift q j)

noncomputable def globalLedgerA (a : A → G → ℝ) (B : A → G → ℕ)
    (face : A → ℤ) (h α : A → ℝ) (i j : A) : ℝ :=
  util (a i) (B j) - face j - h j * α j

noncomputable def globalLedgerP (a : A → G → ℝ) (pay : A → G) (H : ℤ)
    (shift q : A → ℤ) (h : A → ℝ) (i j : A) : ℝ :=
  (a i (pay j) - h j) * globalPaymentQuantity H shift q j

noncomputable def globalLedgerS (a : A → G → ℝ) (pay : A → G)
    (trade : A → G → ℤ) (i j : A) : ℝ :=
  ∑ z, (a i z - a i (pay j)) * (trade j z : ℝ)

theorem globalSettledBundle_value (a : A → G → ℝ) (base B : A → G → ℕ)
    (c : G) (pay : A → G) (X : ℤ) (charge : A → ℤ) (H : ℤ)
    (shift level face q : A → ℤ) (trade : A → G → ℤ) (h α : A → ℝ)
    (hc : ∀ i, a i c = 1) (i j : A) :
    intUtil (a i) (globalSettledBundle base B c pay X charge H shift level face q trade j) =
      util (a i) (base j) + globalLedgerT X charge H shift level q h α j +
      globalLedgerA a B face h α i j + globalLedgerP a pay H shift q h i j +
      globalLedgerS a pay trade i j := by
  rw [globalSettledBundle, settledBundle_observer_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hc i)]
  simp only [Pi.zero_apply, util_zero, add_zero]
  unfold globalLedgerT globalLedgerA globalLedgerP globalLedgerS globalPaymentQuantity
  push_cast
  ring

theorem globalSettledBundle_gap (a : A → G → ℝ) (base B : A → G → ℕ)
    (c : G) (pay : A → G) (X : ℤ) (charge : A → ℤ) (H : ℤ)
    (shift level face q : A → ℤ) (trade : A → G → ℤ) (h α : A → ℝ)
    (hc : ∀ i, a i c = 1) (i j : A) :
    intUtil (a i) (globalSettledBundle base B c pay X charge H shift level face q trade j) -
      intUtil (a i) (globalSettledBundle base B c pay X charge H shift level face q trade i) =
      util (a i) (base j) - util (a i) (base i) +
      (globalLedgerT X charge H shift level q h α j + globalLedgerA a B face h α i j +
        globalLedgerP a pay H shift q h i j + globalLedgerS a pay trade i j) -
      (globalLedgerT X charge H shift level q h α i + globalLedgerA a B face h α i i +
        globalLedgerP a pay H shift q h i i + globalLedgerS a pay trade i i) := by
  rw [globalSettledBundle_value a base B c pay X charge H shift level face q trade h α hc,
    globalSettledBundle_value a base B c pay X charge H shift level face q trade h α hc]
  ring

theorem globalSettledBundle_cross_ef (a : A → G → ℝ) (base B : A → G → ℕ)
    (c : G) (pay : A → G) (X : ℤ) (charge : A → ℤ) (H : ℤ)
    (shift level face q : A → ℤ) (trade : A → G → ℤ) (h α : A → ℝ)
    (hc : ∀ i, a i c = 1) (hp : ∀ i, a i (pay i) = h i)
    (i j : A) (ignored : G → ℕ) (t : ℕ) (m e extra cover : ℝ)
    (ht : 1 ≤ t) (hm : 0 < m) (he : 0 ≤ e)
    (hui : 0 ≤ level i) (huj : level j ≤ 1)
    (hTi : |globalLedgerT X charge H shift level q h α i - X - level i| ≤ chargeError t m + 4)
    (hTj : |globalLedgerT X charge H shift level q h α j - X - level j| ≤ chargeError t m + 4)
    (hAi : 0 ≤ globalLedgerA a B face h α i i)
    (hAj : globalLedgerA a B face h α i j ≤
      (e + 2 * delta t m) * residualBound t / m +
      t * delta t m * (1 + (1 + delta t m) / m) + t * e + extra)
    (hPj : |globalLedgerP a pay H shift q h i j| ≤ ((residualBound t + 1) / m + t + 3) * e)
    (hSi : |globalLedgerS a pay trade i i| < 1)
    (hSj : |globalLedgerS a pay trade i j| < 1 + 20 * t * e)
    (hextra : extra ≤ cover)
    (hmargin : separation t m + slope t m * e + cover ≤
      util (a i) (base i) - util (a i) (base j) - util (a i) ignored) :
    intUtil (a i) (globalSettledBundle base B c pay X charge H shift level face q trade j) +
      util (a i) ignored <
      intUtil (a i) (globalSettledBundle base B c pay X charge H shift level face q trade i) := by
  have hii : globalLedgerP a pay H shift q h i i = 0 := by simp [globalLedgerP, hp i]
  have hn := cross_ledger_margin ht hm he (show (0 : ℝ) ≤ level i by exact_mod_cast hui)
    (show (level j : ℝ) ≤ 1 by exact_mod_cast huj) hTi hTj hAi hAj
    ((le_abs_self _).trans hPj) (abs_lt.mp hSi).1 (abs_lt.mp hSj).2 hextra
  have hg := globalSettledBundle_gap a base B c pay X charge H shift level face q trade h α hc i j
  rw [hii] at hg
  linarith

theorem release_surplus_small {t : ℕ} {m : ℝ}
    (ht : 1 ≤ t) (hm : 0 < m) (hm1 : m ≤ 1) :
    delta t m * (1 + (1 + delta t m) / m) ≤ 1 := by
  have hd := delta_le ht hm1
  have hδ := (delta_pos ht hm).le
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hterm : (t : ℝ) * (delta t m * (1 + (1 + delta t m) / m)) ≤ 3 / 128 := by
    rw [← mul_assoc, scaled_delta ht]
    have heq : m / 128 * (1 + (1 + delta t m) / m) = (m + 1 + delta t m) / 128 := by
      field_simp
      ring
    rw [heq]
    linarith
  have hnonneg : 0 ≤ delta t m * (1 + (1 + delta t m) / m) := by positivity
  have hh := le_mul_of_one_le_left hnonneg ht'
  linarith

variable {C : Type*} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype C] [DecidableEq C]

theorem combined_owner_surplus_nonneg {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ}
    {p : G → ℝ} {winner : A} (B : MultiAwards a h k p winner)
    {f : A → C} {receiver : C} {c : G} {S : Finset G} {N₀ : ℕ} {m δ P : ℝ}
    (R : GlobalRelease a h f receiver c S N₀ m δ P) (i : A) :
    0 ≤ util (a i) (B.bundle i + R.purchases i) - (B.face i + R.face i : ℤ) -
      h i * (B.income i + R.income i) := by
  have hp : 0 ≤ util (a i) (R.purchases i) - R.face i - h i * R.income i := by
    by_cases hi : f i = receiver
    · exact (R.surplus i hi).1
    · obtain ⟨hB, hF, hI⟩ := R.off_class i hi
      simp [hB, hF, hI]
  simp only [util_add, Int.cast_add]
  linarith [B.owner_value i]

theorem combined_class_preferences {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ}
    {p : G → ℝ} {winner : A} (B : MultiAwards a h k p winner)
    {f : A → C} {receiver : C} {c : G} {S : Finset G} {N₀ : ℕ} {m δ P : ℝ}
    (R : GlobalRelease a h f receiver c S N₀ m δ P)
    (hmin : ∀ i, f i = f winner → h winner ≤ h i)
    (i j : A) (hij : f i = f j) :
    util (a i) (B.bundle j + R.purchases j) - (B.face j + R.face j : ℤ) -
        h i * (B.income j + R.income j) ≤
      util (a i) (B.bundle i + R.purchases i) - (B.face i + R.face i : ℤ) -
        h i * (B.income i + R.income i) := by
  have hb := B.class_observer f hmin i j hij
  have hp : util (a i) (R.purchases j) - R.face j - h i * R.income j ≤
      util (a i) (R.purchases i) - R.face i - h i * R.income i := by
    by_cases hi : f i = receiver
    · exact R.preferences i j hi (hij ▸ hi)
    · have hj : f j ≠ receiver := by simpa [← hij] using hi
      obtain ⟨hiB, hiF, hiI⟩ := R.off_class i hi
      obtain ⟨hjB, hjF, hjI⟩ := R.off_class j hj
      simp [hiB, hiF, hiI, hjB, hjF, hjI]
  simp only [util_add, Int.cast_add]
  nlinarith only [hb, hp, B.owner_value i]

theorem combined_batch_deletion {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ}
    {p : G → ℝ} {winner : A} (B : MultiAwards a h k p winner)
    {f : A → C} {receiver : C} {c : G} {S : Finset G} {N₀ : ℕ} {m δ P : ℝ}
    (R : GlobalRelease a h f receiver c S N₀ m δ P)
    (hmin : ∀ i, f i = f winner → h winner ≤ h i)
    (i j : A) (hij : f i = f j) (z : G) (hz : 0 < B.batch.bundle j z) :
    util (a i) (B.bundle j + R.purchases j) - (B.face j + R.face j : ℤ) -
        h i * (B.income j + R.income j) - a i z ≤
      util (a i) (B.bundle i + R.purchases i) - (B.face i + R.face i : ℤ) -
        h i * (B.income i + R.income i) - h i := by
  have hc : util (a i) (B.common.bundle j) ≤ B.common.face j + h i * B.common.income j := by
    by_cases hj : j = winner
    · subst j
      exact B.common.observer_value i winner (hmin i hij)
    · have hzero : B.common.bundle j = 0 := by
        rw [B.common.bundle_eq]
        funext z
        simp [commonBundle, hj]
      rw [hzero, util_zero, B.common.off_income j hj, mul_zero, add_zero]
      exact_mod_cast B.common.face_nonneg j
  have hr : util (a i) (R.purchases j) - R.face j - h i * R.income j ≤
      util (a i) (R.purchases i) - R.face i - h i * R.income i := by
    by_cases hi : f i = receiver
    · exact R.preferences i j hi (hij ▸ hi)
    · have hj : f j ≠ receiver := by simpa [← hij] using hi
      obtain ⟨hiB, hiF, hiI⟩ := R.off_class i hi
      obtain ⟨hjB, hjF, hjI⟩ := R.off_class j hj
      simp [hiB, hiF, hiI, hjB, hjF, hjI]
  have hb := B.batch.deletion_value i j z hz
  have hbi := B.batch.owner_value i
  have hci := B.common.owner_value i
  simp only [MultiAwards.bundle, MultiAwards.face, MultiAwards.income,
    util_add, Pi.add_apply, Int.cast_add]
  nlinarith only [hc, hr, hb, hbi, hci]

theorem combined_payment_bound {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ}
    {p : G → ℝ} {winner : A} (B : MultiAwards a h k p winner)
    {f : A → C} {receiver : C} {c : G} {S : Finset G} {N₀ t : ℕ} {m δ P : ℝ}
    (R : GlobalRelease a h f receiver c S N₀ m δ P) (i j : A) (e G₀ : ℝ)
    (hm : 0 < m) (hj : m ≤ h j) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hcard : Fintype.card G ≤ t)
    (hincome : h j * B.batch.income j ≤ G₀)
    (hprice : |h i - h j| ≤ e + 2 * δ)
    (hspan : ∀ z, 0 < R.purchases j z → a i z - a j z ≤ e) :
    util (a i) (B.bundle j + R.purchases j) - (B.face j + R.face j : ℤ) -
        h j * (B.income j + R.income j) ≤
      (e + 2 * δ) * G₀ / m + t * (δ * (1 + (1 + δ) / m)) + t * e := by
  have hp : 0 ≤ B.batch.income j := B.batch.income_nonneg j
  have hα : B.batch.income j ≤ G₀ / m := by
    apply (le_div_iff₀ hm).mpr
    nlinarith [mul_le_mul_of_nonneg_right hj hp]
  have hinit := B.external_payment_bound i j
  have hbound : |h i - h j| * B.batch.income j ≤ (e + 2 * δ) * G₀ / m := by
    calc
      _ ≤ (e + 2 * δ) * (G₀ / m) :=
        mul_le_mul hprice hα hp (by positivity)
      _ = _ := by ring
  have hr : util (a i) (R.purchases j) - R.face j - h j * R.income j ≤
      t * (δ * (1 + (1 + δ) / m)) + t * e := by
    by_cases hjR : f j = receiver
    · have h := release_external_bound (a i) (a j) (R.purchases j) (R.face j)
        (h j) (R.income j) δ m e he (R.one_copy j) hspan (R.surplus j hjR).2
      have hc : (Fintype.card G : ℝ) ≤ t := by exact_mod_cast hcard
      have hs : 0 ≤ δ * (1 + (1 + δ) / m) := by positivity
      have h₁ := mul_le_mul_of_nonneg_right hc hs
      have h₂ := mul_le_mul_of_nonneg_right hc he
      linarith
    · obtain ⟨hB, hF, hI⟩ := R.off_class j hjR
      rw [hB, hF, hI, util_zero]
      simp only [Int.cast_zero, sub_zero, mul_zero]
      positivity
  simp only [util_add, Int.cast_add]
  nlinarith only [hinit, hbound, hr]

theorem combined_face_bound {a : A → G → ℝ} {h : A → ℝ} {k : G → ℕ}
    {p : G → ℝ} {winner : A} (B : MultiAwards a h k p winner)
    {f : A → C} {receiver : C} {c : G} {S : Finset G} {N₀ t : ℕ} {m δ P : ℝ}
    (R : GlobalRelease a h f receiver c S N₀ m δ P) (i j : A) (e : ℝ)
    (hm : 0 < m) (hj : 0 ≤ h j) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hcard : Fintype.card G ≤ t)
    (hbatch : (Finset.univ.filter (fun z => 0 < highAwardStock p k z)).card ≤ t - 1)
    (ht : 1 ≤ t) (hsmall : δ * (1 + (1 + δ) / m) ≤ 1)
    (hspan : ∀ z, 0 < R.purchases j z → a i z - a j z ≤ e) :
    util (a i) (B.bundle j + R.purchases j) - (B.face j + R.face j : ℤ) -
        h j * (B.income j + R.income j) ≤
      residualBound t + t * e := by
  have hinit := B.external_face_bound i j
  have hα : 0 ≤ h j * B.income j :=
    mul_nonneg hj (add_nonneg (B.batch.income_nonneg j) (B.common.income_nonneg j))
  have hpurchase : util (a i) (R.purchases j) - R.face j - h j * R.income j ≤
      t * (δ * (1 + (1 + δ) / m)) + t * e := by
    by_cases hjR : f j = receiver
    · have h := release_external_bound (a i) (a j) (R.purchases j) (R.face j)
        (h j) (R.income j) δ m e he (R.one_copy j) hspan (R.surplus j hjR).2
      have hc : (Fintype.card G : ℝ) ≤ t := by exact_mod_cast hcard
      have h₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ δ * (1 + (1 + δ) / m) by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hc he
      linarith
    · obtain ⟨hB, hF, hI⟩ := R.off_class j hjR
      rw [hB, hF, hI, util_zero]
      simp only [Int.cast_zero, sub_zero, mul_zero]
      positivity
  have hc : ((Finset.univ.filter (fun z => 0 < highAwardStock p k z)).card : ℝ) ≤ t - 1 := by
    have ht' : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht]; norm_num
    exact (Nat.cast_le.mpr hbatch).trans_eq ht'
  have hdelta : t * (δ * (1 + (1 + δ) / m)) ≤ (t : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
  simp only [util_add, Int.cast_add]
  dsimp [residualBound]
  nlinarith only [hinit, hα, hpurchase, hc, hdelta]

end FairInventories.FullSupport
