import FairInventories.Basic

namespace FairInventories

open Set

private theorem semilinear_integer_bound {M : Type*} [AddCommMonoid M] [AddMonoid.FG M]
    (f : M →+ ℤ) (c : ℝ) : IsSemilinearSet {x : M | (f x : ℝ) ≤ c} := by
  let p := AddMonoidHom.fst M ℕ
  let t := (Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.snd M ℕ)
  have hs := (isSemilinearSet_setOfPred_eq (0 : ℤ) ⌊c⌋
    (f.comp p + t) (0 : M × ℕ →+ ℤ)).image p
  convert hs using 1
  ext x
  change (f x : ℝ) ≤ c ↔ ∃ y : M × ℕ, 0 + (f y.1 + (y.2 : ℤ)) = ⌊c⌋ + 0 ∧ y.1 = x
  rw [← Int.le_floor]
  constructor
  · intro h
    refine ⟨(x, (⌊c⌋ - f x).toNat), ?_, rfl⟩
    simp only [zero_add, add_zero, Int.toNat_of_nonneg (sub_nonneg.mpr h)]
    omega
  · rintro ⟨⟨y,t⟩, hy, rfl⟩
    dsimp at hy ⊢
    omega

variable {A G : Type*} [Fintype A] [Fintype G]

private def totalHom : (A → G → ℕ) →+ (G → ℕ) where
  toFun x z := ∑ a, x a z
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [Finset.sum_add_distrib]

def integerWealth (d : G → ℤ) (a : A) : (A → G → ℕ) →+ ℤ where
  toFun x := ∑ z, d z * x a z
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

private def countHom (a : A) (z : G) : (A → G → ℕ) →+ ℕ :=
  (Pi.evalAddMonoidHom (fun _ : G => ℕ) z).comp (Pi.evalAddMonoidHom (fun _ : A => G → ℕ) a)

/-- The possible total inventories satisfying EFX when the fixed part of each
bundle has known utilities and the remaining utilities are integer linear forms. -/
theorem semilinear_slice_system (v : A → G → ℝ) (d : A → G → ℤ) (u : A → A → ℝ)
    (T : Set (A → G → ℕ)) (hT : IsSemilinearSet T)
    (hu : ∀ x ∈ T, ∀ i a, util (v i) (x a) = (integerWealth (d i) a x : ℝ) + u i a) :
    IsSemilinearSet {k | ∃ x ∈ T, Complete x k ∧ EFX v x} := by
  classical
  let V := fun (i a : A) => integerWealth (d i) a
  let D (i a : A) (z : G) : Set (A → G → ℕ) :=
    {x | x a z = 0} ∪ {x | ((V i a - V i i) x : ℝ) ≤ u i i - u i a + v i z}
  have hD (i a : A) (z : G) : IsSemilinearSet (D i a z) := by
    apply IsSemilinearSet.union _ (semilinear_integer_bound _ _)
    simpa [countHom] using
      isSemilinearSet_setOfPred_eq 0 0 (countHom a z) (0 : (A → G → ℕ) →+ ℕ)
  have hset : IsSemilinearSet (T ∩ ⋂ i, ⋂ a, ⋂ z, D i a z) :=
    hT.inter (IsSemilinearSet.iInter fun i => IsSemilinearSet.iInter fun a =>
      IsSemilinearSet.iInter fun z => hD i a z)
  convert hset.image (totalHom (A := A) (G := G)) using 1
  ext k
  change (∃ x ∈ T, Complete x k ∧ EFX v x) ↔ _
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter, D, Set.mem_union,
    Set.mem_ofPred_eq, AddMonoidHom.sub_apply, Int.cast_sub]
  constructor
  · rintro ⟨x, hx, hk, he⟩
    refine ⟨x, ⟨hx, ?_⟩, funext hk⟩
    intro i a z
    by_cases h : x a z = 0
    · exact Or.inl h
    · right
      have hh := he i a z (Nat.pos_of_ne_zero h)
      rw [hu x hx i a, hu x hx i i] at hh
      dsimp [V]; linarith
  · rintro ⟨x, ⟨hx, hd⟩, rfl⟩
    refine ⟨x, hx, fun _ => rfl, ?_⟩
    intro i a z hz
    have hh := (hd i a z).resolve_left (Nat.ne_of_gt hz)
    rw [hu x hx i a, hu x hx i i]
    dsimp [V] at hh; linarith

private theorem semilinear_hom_eq {M : Type*} [AddCommMonoid M] [AddMonoid.FG M]
    (f : M →+ ℕ) (d : ℕ) : IsSemilinearSet {x | f x = d} := by
  simpa using isSemilinearSet_setOfPred_eq 0 d f (0 : M →+ ℕ)

/-- On a slice whose varying item prices are integers, the fixed outside prices
may be arbitrary reals. Integer prices may differ by agent. -/
theorem feasibleEFX_semilinear_slice (v : A → G → ℝ) (J : Set G) (K : G → ℕ)
    (d : A → G → ℤ) (hd : ∀ a z, z ∈ J → v a z = d a z) :
    IsSemilinearSet {k | (∀ z ∉ J, k z = K z) ∧ FeasibleEFX v k} := by
  classical
  let T (f : A → G → ℕ) : Set (A → G → ℕ) := {x | ∀ a z, z ∉ J → x a z = f a z}
  let vary (a : A) (z : G) := if z ∈ J then d a z else 0
  let fixed (f : A → G → ℕ) (i a : A) := ∑ z, if z ∈ J then 0 else v i z * f a z
  have hTf (f) : IsSemilinearSet (T f) := by
    unfold T
    simp only [Set.ofPred_forall]
    apply IsSemilinearSet.iInter; intro a
    apply IsSemilinearSet.iInter; intro z
    by_cases hz : z ∈ J
    · simp [hz]
    · simpa [hz, countHom] using semilinear_hom_eq (countHom a z) (f a z)
  let I : Set (A → G → ℕ) := Iic (fun _ => K)
  have hI : I.Finite := finite_Iic _
  let S (f : A → G → ℕ) : Set (G → ℕ) := {k | ∃ x ∈ T f, Complete x k ∧ EFX v x}
  have hs (f) : IsSemilinearSet (S f) := by
    apply semilinear_slice_system v vary (fixed f) _ (hTf f)
    intro x hx i a
    simp only [util, integerWealth, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Int.cast_sum, Int.cast_mul, Int.cast_natCast, fixed, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : z ∈ J
    · simp [vary, h, hd i z h]
    · simp [vary, h, hx a z h]
  let box : Set (G → ℕ) := {k | ∀ z ∉ J, k z = K z}
  have hbox : IsSemilinearSet box := by
    unfold box
    simp only [Set.ofPred_forall]
    apply IsSemilinearSet.iInter; intro z
    by_cases hz : z ∈ J
    · simp [hz]
    · simpa [hz] using semilinear_hom_eq (Pi.evalAddMonoidHom (fun _ : G => ℕ) z) (K z)
  convert hbox.inter (IsSemilinearSet.biUnion hI fun f _ => hs f) using 1
  ext k
  simp only [box, S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
  refine and_congr_right fun hk => ?_
  constructor
  · rintro ⟨x,hk',he⟩
    let f (a : A) (z : G) := if z ∈ J then 0 else x a z
    refine ⟨f, ?_, x, ?_, hk', he⟩
    · intro a z
      by_cases hz : z ∈ J
      · simp [f, hz]
      · change f a z ≤ K z
        simpa only [f, ite_eq_right hz, ← hk z hz, ← hk' z] using
          (Finset.single_le_sum (f := fun j => x j z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    · intro a z hz; simp [f,hz]
  · rintro ⟨_, _, x, _, hc, he⟩; exact ⟨x,hc,he⟩

theorem feasibleEFX_rescale (v : A → G → ℝ) (c : A → ℝ) (hc : ∀ i, 0 < c i) (k : G → ℕ) :
    FeasibleEFX (fun i z => c i * v i z) k ↔ FeasibleEFX v k := by
  have he (x : A → G → ℕ) : EFX (fun i z => c i * v i z) x ↔ EFX v x := by
    simp only [EFX, util, mul_assoc, ← Finset.mul_sum, ← mul_sub, mul_le_mul_iff_right₀ (hc _)]
  simp only [FeasibleEFX, he]

/-- A varying slice is integral after positive scaling of individual rows. -/
def IntegralOn (v : A → G → ℝ) (J : Set G) : Prop :=
  ∃ (c : A → ℝ) (d : A → G → ℤ), (∀ i, 0 < c i) ∧ ∀ i z, z ∈ J → c i * v i z = d i z

/-- Once all exceptions occur in bounded-outside slices with integral prices,
both the feasible and infeasible inventory sets are semilinear. -/
theorem feasibleEFX_semilinear_of_localization (v : A → G → ℝ) (L : ℕ)
    (loc : ∀ k, ¬ FeasibleEFX v k → ∃ J, IntegralOn v J ∧ ∀ z ∉ J, k z ≤ L) :
    IsSemilinearSet {k | FeasibleEFX v k} ∧ IsSemilinearSet {k | ¬ FeasibleEFX v k} := by
  classical
  let B (J : Set G) (K : G → ℕ) : Set (G → ℕ) := {k | ∀ z ∉ J, k z = K z}
  have hB (J K) : IsSemilinearSet (B J K) := by
    unfold B; simp only [Set.ofPred_forall]
    apply IsSemilinearSet.iInter; intro z
    by_cases hz : z ∈ J
    · simp [hz]
    · simpa [hz] using semilinear_hom_eq (Pi.evalAddMonoidHom (fun _ : G => ℕ) z) (K z)
  let Bad (J : Set G) (K : G → ℕ) := B J K \ {k | FeasibleEFX v k}
  have hBad (J K) (h : IntegralOn v J) : IsSemilinearSet (Bad J K) := by
    obtain ⟨c,d,hc,hd⟩ := h
    have hf := feasibleEFX_semilinear_slice (fun i z => c i * v i z) J K d hd
    simp only [feasibleEFX_rescale v c hc] at hf
    convert (hB J K).sdiff hf using 1
    ext k; simp [Bad,B]; tauto
  let F : Set (G → ℕ) := Iic (fun _ => L)
  have hF : F.Finite := finite_Iic _
  let Jset : Set (Set G) := {J | IntegralOn v J}
  have hU := IsSemilinearSet.biUnion Jset.toFinite fun J hJ =>
    IsSemilinearSet.biUnion hF fun K _ => hBad J K hJ
  have eqU : {k | ¬ FeasibleEFX v k} = ⋃ J ∈ Jset, ⋃ K ∈ F, Bad J K := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      obtain ⟨J,hJ,hl⟩ := loc k h
      let K (z : G) := if z ∈ J then 0 else k z
      refine ⟨J,hJ,K,?_,⟨?_,h⟩⟩
      · intro z; by_cases hz : z ∈ J <;> simp [K,hz,hl z]
      · intro z hz; simp [K,hz]
    · rintro ⟨_, _, _, _, _, h⟩; exact h
  rw [← eqU] at hU
  exact ⟨by simpa [Set.compl_ofPred] using hU.compl, hU⟩

end FairInventories
