import FairInventories.Projection
import FairInventories.SignedSlice
import FairInventories.FullRounding

namespace FairInventories

open StableEF

variable {A I G : Type*} [Fintype A] [Fintype I] [Fintype G]

/-- Create robust cross-class comparisons without changing any inventory residue
or any outside stock. Within a projected class the added bundles coincide. -/
theorem ProjectedGroups.repair_signed [Nonempty A] {v : A → G → ℝ} {J : Set G} {f : A → I}
    {w : I → G → ℝ} (g : ProjectedGroups v J f w) (hv : ∀ i z, 0 ≤ v i z)
    (x : A → G → ℤ)
    (he : ∀ i j, f i = f j → ∀ z, 0 < x j z ∨ z ∈ J →
      intUtil (v i) (x j) - v i z ≤ intUtil (v i) (x i)) :
    ∃ y, SignedRobust v J y ∧ (∀ i z, z ∉ J → y i z = x i z) ∧
      ∀ z, (∑ a, y a z) ≡ (∑ a, x a z) [ZMOD (Fintype.card A : ℤ)] := by
  classical
  let n := Fintype.card A
  let T := ∑ i, ∑ j, |intUtil (v i) (x j) - intUtil (v i) (x i)|
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨σ,hσ,hgap⟩ := g.uniform_separation
  obtain ⟨b,hb,_,hs⟩ := exists_positive_separating_menu w T σ _ g.unit g.nonneg hT hσ hgap (Nat.le_ceil _)
  have hout (i : I) (z : G) (hz : z ∉ J) : b i z = 0 := by
    by_contra hn; simpa [g.off _ _ hz] using hs i z (Nat.pos_of_ne_zero hn)
  let add (i : I) (z : G) : ℤ := (n : ℤ) * (b i z : ℤ)
  let y (a : A) := x a + add (f a)
  have hoff (a z) (hz : z ∉ J) : y a z = x a z := by simp [y,add,hout _ _ hz]
  have hval (a j) : intUtil (v a) (y j) =
      intUtil (v a) (x j) + (n : ℝ) * util (w (f a)) (b (f j)) := by
    dsimp only [y]
    rw [intUtil_add,← g.transfer_util _ _ (hout _)]
    simp [add,intUtil,util,Finset.mul_sum,mul_left_comm]
  refine ⟨y,?_,hoff,?_⟩
  · intro i j z hz
    rw [hval,hval]
    by_cases h : f i = f j
    · have old : 0 < x j z ∨ z ∈ J := by
        by_cases h' : z ∈ J
        · exact Or.inr h'
        · exact Or.inl (hoff j z h' ▸ hz.resolve_right h')
      have hh := he i j h z old
      rw [h]; linarith
    · have h1 := Finset.single_le_sum (f := fun j => |intUtil (v i) (x j) - intUtil (v i) (x i)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 := Finset.single_le_sum (f := fun i => ∑ j, |intUtil (v i) (x j) - intUtil (v i) (x i)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have hbnd : intUtil (v i) (x j) - intUtil (v i) (x i) ≤ T := (le_abs_self _).trans (h1.trans h2)
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos (α := A)
      have hh := hb _ _ h
      have hh' := mul_le_mul_of_nonneg_left hh (zero_le_one.trans hn)
      nlinarith [hv i z,mul_nonneg (sub_nonneg.mpr hn) hT]
  · intro z
    change (∑ a, (x a z + (n : ℤ) * b (f a) z)) ≡ _ [ZMOD (n : ℤ)]
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    exact Int.modEq_iff_dvd.mpr ⟨-∑ i, (b (f i) z : ℤ),by ring⟩

private def unitVec [DecidableEq G] (h : G) (q : ℤ) (z : G) : ℤ := if z = h then q else 0

private theorem unit_value [DecidableEq G] (u : G → ℝ) (h : G) (q : ℤ) :
    intUtil u (unitVec h q) = u h * q := by simp [intUtil,unitVec,mul_ite]

private theorem signed_agree_on {v w : G → ℝ} {J : Set G} (h : ∀ z ∈ J, v z = w z)
    {b : G → ℤ} (hb : ∀ z ∉ J, b z = 0) : intUtil v b = intUtil w b := by
  apply Finset.sum_congr rfl; intro z _
  by_cases hz : z ∈ J <;> simp [*,h,hb]

/-- One projected class takes the fixed outside pool. Other members take
enough copies of their cheapest positive growing good to cover the winning bid. -/
private theorem pool_class [Nonempty A] (v : A → G → ℝ) (u : G → ℝ) (J : Set G)
    (F : G → ℕ) (hv : ∀ i z, 0 ≤ v i z) (hu : ∀ i z, z ∈ J → v i z = u z)
    (h : G) (hj : h ∈ J) (hp : 0 < u h) (hmin : ∀ z ∈ J, u h ≤ u z) :
    ∃ x : A → G → ℤ, SignedRobust v J x ∧ (∀ a z, z ∉ J → 0 ≤ x a z) ∧
      ∀ z ∉ J, ∑ a, x a z = F z := by
  classical
  let O (z : G) : ℤ := if z ∈ J then 0 else F z
  let W (i : A) := intUtil (v i) O
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ W Finset.univ_nonempty
  let q := ⌈W w / u h⌉
  let x (a : A) := if a = w then O else unitVec h q
  have amt (i : A) : intUtil (v i) (unitVec h q) = u h * q := by rw [unit_value,hu i h hj]
  have ceil₁ : W w ≤ u h * q := by
    have := (div_le_iff₀ hp).mp (Int.le_ceil (W w / u h))
    simpa [q,mul_comm] using this
  have ceil₂ : u h * q < W w + u h := by
    have := (Int.ceil_lt_add_one (W w / u h))
    have h' := mul_lt_mul_of_pos_right this hp
    rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at h'
    simpa [q,mul_comm] using h'
  have xo (a z) (hz : z ∉ J) : x a z = if a = w then (F z : ℤ) else 0 := by
    have hne : z ≠ h := by rintro rfl; exact hz hj
    by_cases ha : a = w <;> simp [x,O,unitVec,hne,hz,ha]
  refine ⟨x,?_,?_,?_⟩
  · intro a b z hdel
    by_cases ha : a = w
    · subst a
      by_cases hb : b = w
      · subst b; linarith [hv w z]
      have hz : z ∈ J := by
        by_contra hh; have h' := hdel.resolve_right hh; simp [xo _ _ hh,hb] at h'
      simp only [x,ite_eq_right hb,ite_eq_left rfl,ite_true,amt,hu w z hz]
      change u h * q - u z ≤ W w
      linarith [hmin z hz]
    · by_cases hb : b = w
      · subst b; simp only [x,ite_eq_left rfl,ite_true,ite_eq_right ha,amt]
        change W a - v a z ≤ u h * q
        linarith [hw a (Finset.mem_univ _),hv a z]
      · simp [x,ha,hb,hv]
  · intro a z hz; rw [xo _ _ hz]; split_ifs <;> positivity
  · intro z hz; simp [xo _ _ hz]

/-- Another projected class absorbs any signed residue stock on J. Transfers of
its cheapest growing good balance its bundles to a spread of at most that price. -/
private theorem residue_class [Nonempty A] (v : A → G → ℝ) (u : G → ℝ) (J : Set G)
    (K : G → ℤ) (hk : ∀ z ∉ J, K z = 0) (hu : ∀ i z, z ∈ J → v i z = u z)
    (h : G) (hj : h ∈ J) (hp : 0 < u h) (hmin : ∀ z ∈ J, u h ≤ u z) :
    ∃ x : A → G → ℤ, SignedRobust v J x ∧ (∀ a z, z ∉ J → x a z = 0) ∧
      ∀ z, ∑ a, x a z = K z := by
  classical
  let a₀ : A := Classical.arbitrary A
  let B (a : A) : G → ℤ := if a = a₀ then K else 0
  let V (a : A) := intUtil u (B a)
  obtain ⟨q,hsum,hq⟩ := FullSupport.balanced_rounding (fun a => V a / u h) 0
  let x (a : A) := B a + unitVec h (q a)
  have ho (a z) (hz : z ∉ J) : x a z = 0 := by
    have hne : z ≠ h := by rintro rfl; exact hz hj
    by_cases ha : a = a₀ <;> simp [x,B,ha,unitVec,hne,hk z hz]
  have val (a b) : intUtil (v a) (x b) = V b + u h * q b := by
    rw [signed_agree_on (hu a) (ho b)]; exact (intUtil_add ..).trans (by rw [unit_value])
  refine ⟨x,?_,ho,?_⟩
  · intro a b z hdel
    have hz : z ∈ J := by by_contra nh; have h' := hdel.resolve_right nh; simp [ho _ _ nh] at h'
    have hh := mul_le_mul_of_nonneg_right (hq b a) hp.le
    simp only [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh
    rw [val,val,hu _ _ hz]; linarith [hmin z hz]
  · intro z; by_cases hz : z = h
    · simp [x,B,unitVec,hz,Finset.sum_add_distrib,ite_apply,hsum]
    · simp [x,B,unitVec,hz,ite_apply]

private def liftClass (p : A → Prop) [DecidablePred p] (x : Subtype p → G → ℤ) (i : A) :
    G → ℤ := if hi : p i then x ⟨i,hi⟩ else 0

private theorem sum_liftClass (p : A → Prop) [DecidablePred p] (x : Subtype p → G → ℤ) (z : G) :
    ∑ i, liftClass p x i z = ∑ i, x i z := by
  classical
  let S := Finset.univ.filter p
  have hS (i : A) : i ∈ S ↔ p i := by simp [S]
  rw [← Finset.sum_subset (Finset.subset_univ S) (by
    intro i _ hi; simp [liftClass, (hS i).not.mp hi])]
  rw [Finset.sum_subtype S hS]
  apply Finset.sum_congr rfl; intro i _; simp [liftClass,i.property]

/-- A fixed outside slice is eventually feasible when all growing columns
have full support and distinguish at least two projected directions. -/
theorem ProjectedGroups.separated_full_certificates [Nonempty A] {v : A → G → ℝ} {J : Set G}
    {f : A → I} {w : I → G → ℝ} (g : ProjectedGroups v J f w) (hv : ∀ i z, 0 ≤ v i z)
    (hJ : J.Nonempty) (hfull : ∀ i z, z ∈ J → 0 < v i z) (F : G → ℕ)
    (a₀ b₀ : A) (hab : f a₀ ≠ f b₀) :
    ∀ r : G → Fin (Fintype.card A), ∃ x, SignedCertificate v J F r x := by
  classical
  have cheapest (a : A) : ∃ h ∈ J, 0 < w (f a) h ∧ ∀ z ∈ J, w (f a) h ≤ w (f a) z := by
    obtain ⟨h,hh,hmin⟩ := Finset.exists_min_image J.toFinite.toFinset (w (f a)) (by simpa using hJ)
    have hj : h ∈ J := by simpa using hh
    exact ⟨h,hj,(g.agree a h hj) ▸ hfull _ _ hj,fun z hz => hmin z (by simpa using hz)⟩
  let P (i : A) := f i = f a₀
  let B (i : A) := f i = f b₀
  let : Nonempty (Subtype P) := ⟨⟨a₀,rfl⟩⟩
  let : Nonempty (Subtype B) := ⟨⟨b₀,rfl⟩⟩
  have hPB (i) (h : P i) : ¬ B i := fun h' => hab (h.symm.trans h')
  have hBP (i) (h : B i) : ¬ P i := fun h' => hPB i h' h
  obtain ⟨hp,hpj,hpv,hpm⟩ := cheapest a₀
  obtain ⟨hb,hbj,hbv,hbm⟩ := cheapest b₀
  obtain ⟨xP,heP,hnP,htP⟩ := pool_class (fun i : Subtype P => v i) (w (f a₀)) J F
    (fun i => hv i) (fun i z hz => (g.agree i z hz).trans (congrFun (congrArg w i.property) z))
    hp hpj hpv hpm
  let XP := liftClass P xP
  intro r
  let K (z : G) : ℤ := if z ∈ J then (r z : ℕ) - ∑ i, XP i z else 0
  obtain ⟨xB,heB,hoB,htB⟩ := residue_class (fun i : Subtype B => v i) (w (f b₀)) J K
    (by intro z hz; simp [K,hz])
    (fun i z hz => (g.agree i z hz).trans (congrFun (congrArg w i.property) z)) hb hbj hbv hbm
  let X (i : A) := XP i + liftClass B xB i
  have Xp (i : A) (hi : P i) : X i = xP ⟨i,hi⟩ := by simp [X,XP,liftClass,hi,hPB _ hi]
  have Xb (i : A) (hi : B i) : X i = xB ⟨i,hi⟩ := by simp [X,XP,liftClass,hi,hBP _ hi]
  have Xo (i : A) (hi : ¬P i) (hi' : ¬B i) : X i = 0 := by simp [X,XP,liftClass,hi,hi']
  have total (z : G) : (∑ i, X i z) = (∑ i, XP i z) + K z := by
    simp [X,Finset.sum_add_distrib,sum_liftClass,htB]
  obtain ⟨y,hey,hoy,hry⟩ := g.repair_signed hv X (by
    intro i j hij z hz
    by_cases hi : P i
    · have hj : P j := hij.symm.trans hi
      rw [Xp i hi,Xp j hj]; rw [Xp j hj] at hz
      exact heP ⟨i,hi⟩ ⟨j,hj⟩ z hz
    by_cases hi' : B i
    · have hj : B j := hij.symm.trans hi'
      rw [Xb i hi',Xb j hj]; rw [Xb j hj] at hz
      exact heB ⟨i,hi'⟩ ⟨j,hj⟩ z hz
    have hj : ¬P j := fun h => hi (hij.trans h)
    have hj' : ¬B j := fun h => hi' (hij.trans h)
    simp [Xo i hi hi',Xo j hj hj',hv])
  refine ⟨y,hey,?_,?_,?_⟩
  · intro i z hz; rw [hoy _ _ hz]
    by_cases hi : P i
    · rw [Xp i hi]; exact hnP _ _ hz
    by_cases hi' : B i
    · simp [Xb i hi',hoB _ _ hz]
    · simp [Xo i hi hi']
  · intro z hz
    have h := hry z
    simpa [total z,K,hz] using h
  · intro z hz
    simp [hoy _ _ hz,total z, K,hz,XP,sum_liftClass,htP _ hz]

theorem ProjectedGroups.separated_full_slice [Nonempty A] {v : A → G → ℝ} {J : Set G}
    {f : A → I} {w : I → G → ℝ} (g : ProjectedGroups v J f w) (hv : ∀ i z, 0 ≤ v i z)
    (hJ : J.Nonempty) (hfull : ∀ i z, z ∈ J → 0 < v i z) (F : G → ℕ)
    (a₀ b₀ : A) (hab : f a₀ ≠ f b₀) :
    ∃ M : ℕ, ∀ k, (∀ z ∈ J, M ≤ k z) → (∀ z ∉ J, k z = F z) → FeasibleEFX v k :=
  eventual_efx_of_signed v J F (g.separated_full_certificates hv hJ hfull F a₀ b₀ hab)

end FairInventories
