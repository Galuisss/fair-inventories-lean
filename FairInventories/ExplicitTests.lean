import FairInventories.NonproportionalBound
import FairInventories.DenseBound

namespace FairInventories.FixedType
open UnitTests StableEF

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A] [DecidableEq A] [DecidableEq G]

private theorem small_pair_trade (α ε : ℝ) (h : Irrational α) (hε : 0 < ε) :
    ∃ u v : ℤ, 0 < u + v*α ∧ u + v*α < ε := by
  let S : AddSubgroup ℝ := {
    carrier := {x | ∃ u v : ℤ, (u : ℝ) + v*α = x}
    zero_mem' := ⟨0,0,by simp⟩
    add_mem' := by
      rintro _ _ ⟨u,v,rfl⟩ ⟨x,y,rfl⟩
      exact ⟨u+x,v+y,by push_cast; ring⟩
    neg_mem' := by rintro _ ⟨u,v,rfl⟩; exact ⟨-u,-v,by push_cast; ring⟩ }
  have hsub : AddSubgroup.closure {α,1} ≤ S := (AddSubgroup.closure_le S).mpr
    (Set.pair_subset_iff.mpr ⟨⟨0,1,by simp⟩,⟨1,0,by simp⟩⟩)
  have hd : Dense (S : Set ℝ) := ((dense_addSubgroupClosure_pair_iff (a := α) (b := 1)).mpr
    (by simpa using h)).mono hsub
  obtain ⟨x,⟨u,v,he⟩,hl,hr⟩ := hd.exists_between hε
  exact ⟨u,v,he ▸ hl,he ▸ hr⟩

theorem irrational_ratio {v : A → G → ℝ} {c z : G} (hc : ∀ a, 0 < v a c)
    (hray : OnRay v c z) (hnc : ¬ Commensurate v c z) (i : A) : Irrational (inUnits v c i z) := by
  obtain ⟨α,ha,h⟩ := hray
  have hprice : inUnits v c i z = α := by unfold inUnits; rw [h]; field_simp [(hc i).ne']
  rw [hprice]
  rintro ⟨q,hq⟩
  have hq0 : 0 < q := Rat.cast_pos.mp (hq ▸ ha)
  apply hnc
  refine ⟨q.den,q.den_pos,q.num.toNat,by have := Rat.num_pos.mpr hq0; omega,?_⟩
  intro a; rw [h a,← hq,Rat.cast_def]
  have hc' : ((q.num.toNat : ℕ) : ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hq0).le
  rw [hc']; field_simp [show (q.den : ℝ) ≠ 0 by exact_mod_cast q.den_nz]

noncomputable def priceSpread (t R : ℕ) (η : ℝ) : ℝ := t * ((R : ℝ)+1) / η

noncomputable def tradeCost (n : ℕ) (T β : ℝ) (u v : ℤ) : ℕ :=
  (n-1) * ⌈T/β⌉₊ * max u.natAbs v.natAbs

/-- Section 4's explicit box: R for nonproportional types, enlarged by the
two-coordinate payment cost for each irrational column multiple. -/
noncomputable def box (v : A → G → ℝ) (c : G) (i : A) (R₀ : ℕ) (η : ℝ) (u w : G → ℤ) : ℕ := by
  classical
  let I := Finset.univ.filter (fun z => OnRay v c z ∧ ¬ Commensurate v c z)
  exact max R₀ (I.sup fun z => Fintype.card A * tradeCost (Fintype.card A)
    (priceSpread (Fintype.card G) R₀ η) (u z + w z * inUnits v c i z) (u z) (w z))

theorem exists_trades (v : A → G → ℝ) (c : G) (i : A) (hc : ∀ i, 0 < v i c) (η : ℝ) (hη : 0 < η) :
    ∃ u w : G → ℤ, ∀ z, OnRay v c z → ¬ Commensurate v c z →
      let β := (u z : ℝ) + w z * inUnits v c i z
      0 < β ∧ β < η/(2*Fintype.card A) := by
  classical
  have ex (z : G) : ∃ u w : ℤ, OnRay v c z → ¬Commensurate v c z →
      0 < u + w*inUnits v c i z ∧ u+w*inUnits v c i z < η/(2*Fintype.card A) := by
    by_cases h : OnRay v c z ∧ ¬Commensurate v c z
    · obtain ⟨u,w,hb⟩ := small_pair_trade _ (η/(2*Fintype.card A)) (irrational_ratio hc h.1 h.2 i) (by positivity)
      exact ⟨u,w,fun _ _ => hb⟩
    · exact ⟨0,0,fun a b => (h ⟨a,b⟩).elim⟩
  choose u w huw using ex
  exact ⟨u,w,huw⟩

private theorem dense_column_feasible (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z)
    (hv1 : ∀ i z, v i z ≤ 1) (live : ∀ z, ∃ a, 0 < v a z) (η : ℝ) (hη : 0 < η)
    (hp : ∀ i z, 0 < v i z → η ≤ v i z) (c z : G) (a₀ : A) (hc : ∀ i, 0 < v i c)
    (hz : OnRay v c z) (hne : c ≠ z) (R₀ : ℕ) (k : G → ℕ) (ho : ∀ h, ¬ OnRay v c h → k h ≤ R₀)
    (u w : ℤ) (hβ : 0 < (u:ℝ) + w*inUnits v c a₀ z) (hsmall : (u:ℝ)+w*inUnits v c a₀ z < η/(2*Fintype.card A))
    (hn : 2 ≤ Fintype.card A)
    (hstock : let E := tradeCost (Fintype.card A) (priceSpread (Fintype.card G) R₀ η) (u+w*inUnits v c a₀ z) u w
      Fintype.card A * E ≤ k c ∧ Fintype.card A * E ≤ k z) : FeasibleEFX v k := by
  classical
  let b := inUnits v c
  have hprice (i h) (hh : OnRay v c h) : b i h = b a₀ h := by
    obtain ⟨α,_,ha⟩ := hh
    simp only [b,inUnits,ha]
    field_simp [(hc i).ne',(hc a₀).ne']
  have win (j : G) : ∃ a, ∀ i, b i j ≤ b a j := by
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun i => b i j) Finset.univ_nonempty
    exact ⟨a,fun i => ha i (Finset.mem_univ _)⟩
  choose winner hw using win
  let p (j : G) := b (winner j) j
  have pmin (j : G) : η ≤ p j := by
    obtain ⟨i,hi⟩ := live j
    apply (hp i j hi).trans
    apply le_trans _ (hw j i)
    have hle : 1 ≤ (v i c)⁻¹ := (one_le_inv₀ (hc i)).mpr (hv1 i c)
    simpa [b,inUnits] using mul_le_mul_of_nonneg_right hle hi.le
  have pmax (j : G) : p j ≤ 1/η := by
    let i := winner j
    change (v i c)⁻¹ * v i j ≤ 1/η
    calc _ ≤ (v i c)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hv1 i j) (inv_pos.mpr (hc i)).le
         _ ≤ _ := by simpa only [mul_one,one_div] using inv_anti₀ hη (hp i c (hc i))
  let J := Finset.univ.filter (OnRay v c)
  have hJ (j) : j ∈ J ↔ OnRay v c j := by simp [J]
  have hcJ : c ∈ J := (hJ _).mpr ⟨1,one_pos,by simp⟩
  have hzJ : z ∈ J := (hJ _).mpr hz
  have hcom (i j) (hj : j ∈ J) : b i j = p j := (hprice i j ((hJ _).mp hj)).trans
    (hprice _ j ((hJ _).mp hj)).symm
  let l : G → ℤ := Pi.single c u + Pi.single z w
  let β := (u : ℝ)+w*b a₀ z
  let T := priceSpread (Fintype.card G) R₀ η
  have hval : intUtil p l = β := by
    have hs (j : G) (t : ℤ) : intUtil p (Pi.single j t) = p j * t := by simp [intUtil,Pi.single_apply,mul_ite]
    rw [show l = Pi.single c u + Pi.single z w from rfl,intUtil_add,hs,hs,← hcom a₀ c hcJ,← hcom a₀ z hzJ]
    change b a₀ c * u + b a₀ z * w = _; rw [show b a₀ c = 1 from inUnits_one hc a₀]; dsimp [β]; ring
  apply (inUnits_feasible hc _).mp
  apply dense_stock_bound b J k p (fun j => hη.trans_le (pmin j)) (1/η) pmax (by positivity)
    hcom (fun i j => hw j i) (fun j => ⟨winner j,rfl⟩) R₀ (fun j hh => ho j (mt (hJ _).mpr hh))
    l (by intro j hh
          have h₁ : j ≠ c := fun h => hh (h ▸ hcJ)
          have h₂ : j ≠ z := fun h => hh (h ▸ hzJ)
          simp [l,Pi.single_eq_of_ne h₁,Pi.single_eq_of_ne h₂]) β T hβ hval ?_ ?_ ?_
  · intro j; apply (pmin j).trans'
    have hdiv : η/(2*Fintype.card A) ≤ η := (div_le_iff₀ (by positivity)).mpr (by
      have : (2:ℝ) ≤ Fintype.card A := by exact_mod_cast hn
      nlinarith)
    exact hsmall.le.trans hdiv
  · simp [T,priceSpread,div_eq_mul_inv]
  · intro j hj
    let E := tradeCost (Fintype.card A) T β u w
    have he (a : ℤ) (ha : a.natAbs ≤ max u.natAbs w.natAbs) :
        Fintype.card A * ⌈T/β⌉₊ * a.natAbs ≤ Fintype.card A * E := by
      have h1 : ⌈T/β⌉₊ ≤ (Fintype.card A-1) * ⌈T/β⌉₊ :=
        (Nat.le_mul_of_pos_left _ (by omega))
      dsimp [E,tradeCost]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 ha)
    have h' : j = c ∨ j = z := by
      by_contra! hh; exact hj (by simp [l,Pi.single_eq_of_ne hh.1,Pi.single_eq_of_ne hh.2])
    rcases h' with rfl | rfl
    · simp only [l,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hne,add_zero,← Int.natCast_natAbs]
      exact_mod_cast (he u (le_max_left ..)).trans hstock.1
    · simp only [l,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hne.symm,zero_add,← Int.natCast_natAbs]
      exact_mod_cast (he w (le_max_right ..)).trans hstock.2

/-- The explicit D in Theorem 4.4 satisfies the outside-stock bound needed by
the unit-instance reduction. The two-coordinate trades may be chosen arbitrarily
subject to the paper's precision condition. -/
theorem explicit_outside_bound (v : A → G → ℝ) (hv : ∀ i z, 0 ≤ v i z) (hv1 : ∀ i z, v i z ≤ 1)
    (live : ∀ z, ∃ a, 0 < v a z) (hn : 2 ≤ Fintype.card A) (η σ : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hs : 0 < σ) (hs1 : σ ≤ 1) (hp : ∀ i z, 0 < v i z → η ≤ v i z)
    (c : G) (a : A) (hc : ∀ i, 0 < v i c) (hsep : MixedSeparated v c σ)
    (loc : ∀ k J, J.Nonempty → OnSlice k J → (∀ n, ¬ FeasibleEFX v (k n)) → ∃ g ∈ J, PhysicalUnit v J g)
    (u w : G → ℤ) (htrade : ∀ z, OnRay v c z → ¬ Commensurate v c z →
      let β := (u z : ℝ) + w z * inUnits v c a z
      0 < β ∧ β < η/(2*Fintype.card A)) :
    OutsideBound v c (box v c a (R (Fintype.card A) (mixedB η) σ) η u w) := by
  classical
  let R₀ := R (Fintype.card A) (mixedB η) σ
  let D := box v c a R₀ η u w
  have hRD : R₀ ≤ D := le_max_left ..
  have each (z : G) : ∃ L, ∀ k, L ≤ k c → ¬ FeasibleEFX v k → ¬ Commensurate v c z → k z < D := by
    by_contra! h
    choose k hkc hf hnc hd using h
    obtain ⟨φ,J,hφ,hJ⟩ := extract_slice k
    let K := k ∘ φ
    have hcJ : c ∈ J := by
      by_contra hh
      let N := K 0 c + 1
      have he := hJ.2 c hh N
      change K N c = K 0 c at he
      have h₁ : N ≤ φ N := hφ.id_le N
      have h₂ : φ N ≤ K N c := hkc _
      dsimp [N] at h₁ h₂ he; omega
    obtain ⟨g,hg,hphys⟩ := loc K J ⟨c,hcJ⟩ hJ (fun n => hf _)
    have smallOn (j : G) (hh : ¬OnRay v c j) (n : ℕ) : K n j < R₀ := by
      have hj : j ∉ J := fun hj => hh (ray_of_common_unit hphys hcJ hj)
      have hfix := hJ.2 j hj n
      change K n j = K 0 j at hfix
      rw [hfix]
      exact small_on_failing_slice v hv hv1 live η σ hη hη1 hs hs1 hp c hc hsep K J hcJ hJ
        (fun n => hf _) g hg hphys j hh
    by_cases hz : OnRay v c z
    · have hh := hnc 0
      have trade := htrade z hz hh
      have hne : c ≠ z := fun he => hh (he ▸ (div_refl v c).commensurate)
      let E := tradeCost (Fintype.card A) (priceSpread (Fintype.card G) R₀ η)
        (u z + w z * inUnits v c a z) (u z) (w z)
      have hED : Fintype.card A * E ≤ D := by
        apply le_trans _ (le_max_right ..)
        exact Finset.le_sup (f := fun j => Fintype.card A *
          tradeCost (Fintype.card A) (priceSpread (Fintype.card G) R₀ η)
            (u j+w j*inUnits v c a j) (u j) (w j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,hh⟩)
      obtain ⟨m,hm⟩ := hJ.1 c hcJ D
      apply hf (φ m)
      exact dense_column_feasible v hv hv1 live η hη hp c z a hc hz hne R₀ (K m)
        (fun j hj => (smallOn j hj m).le) (u z) (w z) trade.1 trade.2 hn
        ⟨hED.trans (hm m le_rfl),hED.trans (hd _)⟩
    · exact (smallOn z hz 0).not_ge (hRD.trans (hd _))
  choose L hL using each
  refine ⟨∑ z,L z,?_⟩
  intro k hh hf z hz
  exact hL z k ((Finset.single_le_sum (f := L) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)).trans hh) hf hz

end FairInventories.FixedType
