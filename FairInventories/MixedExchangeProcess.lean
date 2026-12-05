import FairInventories.MixedExchange

namespace FairInventories
namespace MixedExchange

variable {A G I : Type*} [Fintype A] [Fintype G]

def PaymentShape (J : Set G) (h : Option G) (b : ℕ) (x : G → ℕ) : Prop :=
  match h with
  | none => ∀ z ∈ J, x z = 0
  | some c => 0 < x c ∧ x c ≤ b ∧ ∀ z ∈ J, z ≠ c → x z = 0

def ClassEFX (v : A → G → ℝ) (cls : A → I) (x : A → G → ℕ) : Prop :=
  ∀ a b, cls a = cls b → ∀ z, 0 < x b z → util (v a) (x b) - v a z ≤ util (v a) (x a)

theorem classEFX_add_of_new_prices {v : A → G → ℝ} {cls : A → I}
    {x y : A → G → ℕ} (hx : ClassEFX v cls x)
    (hshare : ∀ a b, cls a = cls b → y a = y b)
    (hnew : ∀ a b, cls a = cls b → ∀ z, 0 < y a z →
      util (v a) (x b) - util (v a) (x a) ≤ v a z) :
    ClassEFX v cls (fun a => x a + y a) := by
  intro a b hab z hz
  have hy : y b = y a := (hshare a b hab).symm
  simp only [util_add]
  rw [hy]
  by_cases hxz : 0 < x b z
  · have he := hx a b hab z hxz
    linarith
  · have hyz : 0 < y a z := by
      change 0 < x b z + y b z at hz
      rw [hy] at hz
      omega
    have he := hnew a b hab z hyz
    linarith

def Admissible (v : A → G → ℝ) (cls : A → I) (h : A → Option G)
    (J : Set G) (k : G → ℕ) (b : ℕ) (x : A → G → ℕ) : Prop :=
  (∀ z ∉ J, allocated x z ≤ k z) ∧
    (∀ a, PaymentShape J (h a) b (x a)) ∧ ClassEFX v cls x ∧
    (∀ i, h i ≠ none → ∀ j, util (v i) (x j) - util (v i) (x i) ≤ b) ∧
    (∀ i, h i = none → ∀ j, h j ≠ none → util (v i) (x j) ≤ util (v i) (x i))

noncomputable def outsidePool (J : Set G) (k : G → ℕ) (x : A → G → ℕ) : G → ℕ := by
  classical
  exact fun z => if z ∈ J then 0 else k z - allocated x z

noncomputable def initialPayments (h : A → Option G) : A → G → ℕ := by
  classical
  exact fun a => match h a with
    | none => 0
    | some c => Pi.single c 1

theorem initial_admissible (v : A → G → ℝ) (cls : A → I) (h : A → Option G)
    (J : Set G) (k : G → ℕ) (b : ℕ) (hb : 1 ≤ b)
    (hv : ∀ a z, 0 ≤ v a z)
    (hclass : ∀ a i, cls a = cls i → h a = h i)
    (hinside : ∀ a c, h a = some c → c ∈ J)
    (hprice : ∀ a z, z ∈ J → v a z ≤ 1)
    (hzero : ∀ a, h a = none → ∀ z ∈ J, v a z = 0) :
    Admissible v cls h J k b (initialPayments h) := by
  classical
  have hutil (i a : A) : util (v i) (initialPayments h a) =
      match h a with | none => 0 | some c => v i c := by
    cases ha : h a <;> simp [initialPayments, ha, util_single]
  have hown0 (i : A) : 0 ≤ util (v i) (initialPayments h i) := by
    rw [hutil]
    cases hi : h i with
    | none => exact le_rfl
    | some c => exact hv i c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have he (a : A) : initialPayments h a z = 0 := by
      cases ha : h a with
      | none => simp [initialPayments, ha]
      | some c =>
        have hzc : z ≠ c := by intro he; subst z; exact hz (hinside a c ha)
        simp [initialPayments, ha, hzc]
    simp [allocated, he]
  · intro a
    cases ha : h a with
    | none => simp [PaymentShape, initialPayments, ha]
    | some c => simp [PaymentShape, initialPayments, ha, hb, Pi.single_apply]
  · intro a i hcls z _
    have he : initialPayments h i = initialPayments h a := by
      simp only [initialPayments]
      rw [hclass a i hcls]
    rw [he]
    exact sub_le_self _ (hv a z)
  · intro i _ a
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hc : util (v i) (initialPayments h a) ≤ 1 := by
      rw [hutil]
      cases ha : h a with
      | none => norm_num
      | some c => exact hprice i c (hinside a c ha)
    linarith [hown0 i]
  · intro i hi a _
    have he : util (v i) (initialPayments h a) = 0 := by
      rw [hutil]
      cases ha : h a with
      | none => rfl
      | some c => exact hzero i hi c (hinside a c ha)
    rw [he]
    exact hown0 i

theorem update_preserves_admissible [DecidableEq A]
    {v : A → G → ℝ} {cls : A → I} {h : A → Option G}
    {J : Set G} {k : G → ℕ} {b : ℕ} {x : A → G → ℕ} (hx : Admissible v cls h J k b x)
    (a : A) (T : G → ℕ)
    (hshape : PaymentShape J (h a) b T)
    (hstock : ∀ z ∉ J, T z ≤ outsidePool J k x z)
    (hbetter : util (v a) (x a) ≤ util (v a) T)
    (hdelete : ∀ i, cls i = cls a → ∀ z, 0 < T z →
      util (v i) T - v i z ≤ util (v i) (x i))
    (hgap : ∀ i, h i ≠ none → util (v i) T - util (v i) (x i) ≤ b)
    (hzero : h a ≠ none → ∀ i, h i = none → util (v i) T ≤ util (v i) (x i)) :
    Admissible v cls h J k b (Function.update x a T) := by
  classical
  let y := Function.update x a T
  have hybetter (i : A) : util (v i) (x i) ≤ util (v i) (y i) := by
    by_cases hi : i = a
    · subst i; simpa [y] using hbetter
    · simp [y, hi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have halloc : allocated y z ≤ allocated x z + T z := by
      calc
        allocated y z ≤ ∑ i, (x i z + if i = a then T z else 0) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i = a <;> simp [y, hi]
        _ = allocated x z + T z := by simp [allocated, Finset.sum_add_distrib]
    have hs := hstock z hz
    simp [outsidePool, hz] at hs
    have hc := hx.1 z hz
    change allocated y z ≤ k z
    omega
  · intro i
    by_cases hi : i = a
    · subst i; simpa [y] using hshape
    · simpa [y, hi] using hx.2.1 i
  · intro i j hij z hz
    apply le_trans _ (hybetter i)
    by_cases hj : j = a
    · subst j
      simpa [y] using hdelete i hij z (by simpa [y] using hz)
    · simpa [y, hj] using hx.2.2.1 i j hij z (by simpa [y, hj] using hz)
  · intro i hi j
    have hob := hybetter i
    by_cases hj : j = a
    · subst j
      have ht := hgap i hi
      simpa only [y, Function.update_self] using (by linarith : util (v i) T - util (v i) (y i) ≤ b)
    · have ho := hx.2.2.2.1 i hi j
      simpa [y, hj] using (by linarith : util (v i) (x j) - util (v i) (y i) ≤ b)
  · intro i hi j hj
    apply le_trans _ (hybetter i)
    by_cases hja : j = a
    · subst j
      simpa [y] using hzero hj i hi
    · simpa [y, hja] using hx.2.2.2.2 i hi j hj

theorem admissible_finite (v : A → G → ℝ) (cls : A → I) (h : A → Option G)
    (J : Set G) (k : G → ℕ) (b : ℕ) :
    {x | Admissible v cls h J k b x}.Finite := by
  classical
  refine (Set.finite_Iic (fun _a : A => fun z => k z + b)).subset ?_
  intro x hx a z
  by_cases hz : z ∈ J
  · have hs := hx.2.1 a
    cases hh : h a with
    | none =>
      simp only [hh, PaymentShape] at hs
      have he : x a z = 0 := hs z hz
      simp [he]
    | some c =>
      simp only [hh, PaymentShape] at hs
      by_cases hzc : z = c
      · subst z
        exact hs.2.1.trans (Nat.le_add_left _ _)
      · have he := hs.2.2 z hz hzc; simp [he]
  · have hs := Finset.single_le_sum (fun i _ => Nat.zero_le (x i z)) (Finset.mem_univ a)
    change x a z ≤ allocated x z at hs
    have htot := hx.1 z hz
    change x a z ≤ k z + b
    omega

/-- The cheapest-good exchanges terminate with a pool unenvied by every agent.
Payment coordinates use at most `b` copies per recipient throughout. -/
theorem exists_pool_closed (v : A → G → ℝ) (cls : A → I) (h : A → Option G)
    (J : Set G) (k : G → ℕ) (b : ℕ) (hb : 1 ≤ b)
    (hv : ∀ a z, 0 ≤ v a z)
    (hclass : ∀ a i, cls a = cls i → h a = h i)
    (hinside : ∀ a c, h a = some c → c ∈ J)
    (hprice : ∀ a z, z ∈ J → v a z ≤ 1)
    (hzero : ∀ a, h a = none → ∀ z ∈ J, v a z = 0)
    (hpay : ∀ a c, h a = some c → ∀ z ∉ J, v a z ≤ v a c * b)
    (houtside : ∀ a, h a ≠ none → ∀ z ∉ J, v a z ≤ b) :
    ∃ x, Admissible v cls h J k b x ∧
      ∀ a, util (v a) (outsidePool J k x) ≤ util (v a) (x a) := by
  classical
  let S : Set (A → G → ℕ) := {x | Admissible v cls h J k b x}
  have hf : S.Finite := admissible_finite v cls h J k b
  have hn : hf.toFinset.Nonempty :=
    ⟨initialPayments h, hf.mem_toFinset.mpr
      (initial_admissible v cls h J k b hb hv hclass hinside hprice hzero)⟩
  let W (x : A → G → ℕ) := ∑ a, util (v a) (x a)
  obtain ⟨x, hxmem, hmax⟩ := Finset.exists_max_image hf.toFinset W hn
  have hx : Admissible v cls h J k b x := hf.mem_toFinset.mp hxmem
  refine ⟨x, hx, ?_⟩
  by_contra! hbad
  obtain ⟨i, hi⟩ := hbad
  let want (T : G → ℕ) := ∃ a, util (v a) (x a) < util (v a) T
  obtain ⟨T, hTpool, hmin⟩ :=
    exists_minimal_le_of_wellFoundedLT want (outsidePool J k x) ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hmin.1
  have hTJ (z : G) (hz : z ∈ J) : T z = 0 := by
    have ht := hTpool z
    simp [outsidePool, hz] at ht
    exact ht
  have hdel : ∀ a z, 0 < T z → util (v a) T - v a z ≤ util (v a) (x a) := by
    intro a z hz
    rw [← util_drop hz]
    by_contra! hd
    have hle : Function.update T z (T z - 1) ≤ T := by
      intro j
      by_cases hj : j = z <;> simp [hj]
    have := hmin.2 (show want _ from ⟨a, hd⟩) hle z
    simp only [Function.update_self] at this
    omega
  have hex : ∃ g, 0 < T g := by
    by_contra! hno
    have hz : T = 0 := by
      ext g
      simp only [Pi.zero_apply]
      have := hno g
      omega
    rw [hz, util_zero] at hi
    have hown : 0 ≤ util (v i) (x i) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hv i z) (Nat.cast_nonneg _)
    linarith
  obtain ⟨g, hg⟩ := hex
  have hgout : g ∉ J := by intro hgJ; rw [hTJ g hgJ] at hg; omega
  have hstep : ∃ a T', Admissible v cls h J k b (Function.update x a T') ∧
      util (v a) (x a) < util (v a) T' := by
    by_cases hz : ∃ a, h a = none ∧ util (v a) (x a) < util (v a) T
    · obtain ⟨a, ha, himprove⟩ := hz
      refine ⟨a, T, ?_, himprove⟩
      apply update_preserves_admissible hx a T
      · simpa [PaymentShape, ha] using hTJ
      · intro z _; exact hTpool z
      · exact himprove.le
      · intro j _ z hz; exact hdel j z hz
      · intro j hj
        have hd := hdel j g hg
        have hp := houtside j hj g hgout
        linarith
      · intro hne; exact (hne ha).elim
    · have hin : h i ≠ none := by
        intro he
        exact hz ⟨i, he, hi⟩
      obtain ⟨c, hic⟩ := Option.ne_none_iff_exists'.mp hin
      have hcJ := hinside i c hic
      let D := Function.update T g (T g - 1)
      have hDT : D ≤ T := by
        intro z
        by_cases hz : z = g <;> simp [D, hz]
      have hDc : D c = 0 := by
        have ht := hDT c
        change D c ≤ T c at ht
        rw [hTJ c hcJ] at ht
        exact Nat.eq_zero_of_le_zero ht
      have hsafe (a : A) : util (v a) D ≤ util (v a) (x a) := by
        simpa [D, util_drop hg] using hdel a g hg
      have hcandidate : util (v i) (x i) < util (v i) (D + Pi.single c b) :=
        cheapest_replacement_improves hg hi (hpay i c hic g hgout)
      obtain ⟨a, hacls, T', hT', himprove, hpos, hcount, hdelete⟩ :=
        exists_cheapest_improving_bundle v {a | cls a = cls i}
          (fun a => util (v a) (x a)) D (Pi.single c b) c b hv hDc
          (fun z hz => by simp [Pi.single_apply, hz]) (by simp)
          (fun a _ => hsafe a) ⟨i, rfl, hcandidate⟩
      have hac : h a = some c := (hclass a i hacls).trans hic
      have hTstock (z : G) (hz : z ≠ c) : T' z ≤ D z := by
        simpa [Pi.single_apply, hz] using hT' z
      have hshape : PaymentShape J (h a) b T' := by
        rw [hac]
        refine ⟨hpos, hcount, ?_⟩
        intro z hz hzc
        have hle := (hTstock z hzc).trans (hDT z)
        rw [hTJ z hz] at hle
        omega
      have hgaps (j : A) : util (v j) T' ≤ util (v j) D + v j c * b := by
        have hm := util_mono (hv j) hT'
        simpa [util_add, util_single] using hm
      refine ⟨a, T', ?_, himprove⟩
      apply update_preserves_admissible hx a T' hshape
      · intro z hz
        have hzc : z ≠ c := by intro he; subst z; exact hz hcJ
        exact (hTstock z hzc).trans ((hDT z).trans (hTpool z))
      · exact himprove.le
      · intro j hj z hz
        exact hdelete j (hj.trans hacls) z hz
      · intro j _
        have hm := hgaps j
        have hs := hsafe j
        have hp := hprice j c hcJ
        have hmul := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
        nlinarith
      · intro _ j hj
        have hm := hgaps j
        have hs := hsafe j
        rw [hzero j hj c hcJ, zero_mul] at hm
        linarith
  obtain ⟨a, T', hnew, himprove⟩ := hstep
  have hW : W x < W (Function.update x a T') := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : j = a
      · subst j; simpa using himprove.le
      · simp [hj]
    · exact ⟨a, Finset.mem_univ _, by simpa using himprove⟩
  exact hW.not_ge (hmax _ (hf.mem_toFinset.mpr hnew))

theorem payment_stock_le {v : A → G → ℝ} {cls : A → I} {h : A → Option G}
    {J : Set G} {k : G → ℕ} {b : ℕ} {x : A → G → ℕ}
    (hx : Admissible v cls h J k b x) (z : G) (hz : z ∈ J) :
    allocated x z ≤ Fintype.card A * b := by
  calc
    allocated x z ≤ ∑ _a : A, b := by
      apply Finset.sum_le_sum
      intro a _
      have hs := hx.2.1 a
      cases hh : h a with
      | none =>
        simp only [hh, PaymentShape] at hs
        simp [hs z hz]
      | some c =>
        simp only [hh, PaymentShape] at hs
        by_cases hzc : z = c
        · simpa [hzc] using hs.2.1
        · simp [hs.2.2 z hz hzc]
    _ = _ := by simp

theorem outside_conservation {v : A → G → ℝ} {cls : A → I} {h : A → Option G}
    {J : Set G} {k : G → ℕ} {b : ℕ} {x : A → G → ℕ}
    (hx : Admissible v cls h J k b x) (z : G) (hz : z ∉ J) :
    allocated x z + outsidePool J k x z = k z := by
  simp only [outsidePool, dite_eq_ite, ite_eq_right hz]
  exact Nat.add_sub_of_le (hx.1 z hz)

end MixedExchange
end FairInventories
