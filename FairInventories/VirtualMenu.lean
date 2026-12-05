import FairInventories.ReferenceBudget

namespace FairInventories.FixedType

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A] [DecidableEq A] [DecidableEq G]

theorem prepare_distinguished_stock (w u : A → G → ℝ) (S : Finset G) (g z : G)
    (hg : g ∈ S) (hz : z ∈ S) (hne : g ≠ z) (F : G → ℕ) (hF : ∀ h ∈ S, h ≠ z → F h = 0)
    (hw : ∀ i h, 0 ≤ w i h) (hu : ∀ i, u i ⬝ᵥ u i = 1) (hnn : ∀ i h, 0 ≤ u i h)
    (hout : ∀ i h, h ∉ S → u i h = 0) (heq : ∀ i h, h ∈ S → w i h = u i h)
    (hcoin : ∀ i, 0 < w i g) (hpos : ∃ i, 0 < w i z) (distinct : ∃ i j, u i ≠ u j)
    (b : ℕ) (hb : 0 < b)
    (ratio : ∀ i h j, h ∈ S → j ∈ S → 0 < w i j → w i h ≤ b * w i j)
    (σ : ℝ) (hs : 0 < σ) (hs1 : σ ≤ 1)
    (sep : ∀ i j, u i ≠ u j → σ^2 ≤ 1-u i ⬝ᵥ u j)
    (m : G → ℕ) (common : ∀ i h, h ∈ S → h ≠ z → w i h = m h * w i g)
    (hR : R (Fintype.card A) b σ ≤ F z) :
    ∃ M : ℕ, ∀ k, (∀ h ∈ ({g} : Set G), M ≤ k h) →
      (∀ h ∉ ({g} : Set G), k h = F h) → FeasibleEFX w k := by
  classical
  let n := Fintype.card A
  let T := 2*((n:ℝ)+b)
  let H₁ := menuBound (b+1) σ
  let H₂ := menuBound T σ
  let pool := Function.update F z 0
  have hpay (i h) (hh : cheapestPositive (u i) = some h) : u i g ≤ u i h * b := by
    have hp := (cheapestPositive_spec hh).1
    have hmem : h ∈ S := by by_contra ho; simp [hout i h ho] at hp
    rw [← heq i g hg,← heq i h hmem,mul_comm]
    exact ratio i g h hg hmem ((heq i h hmem).symm ▸ hp)
  obtain ⟨a,d,pay,_,_,hlim,hpaypos,hident,hefx,hcross,hmargin⟩ :=
    prepare_positive_pool w u S g pool b H₁ σ hb hg hw hu hnn hout heq hcoin hpay hs sep
      (by dsimp only [H₁,menuBound]; rw [show ((b:ℝ)+1)+1=b+2 by ring]; exact Nat.le_ceil _)
  obtain ⟨a₁,a₂,h12⟩ := distinct
  have hB : ∃ b₀, u b₀ ≠ u a := by
    by_contra! h; exact h12 ((h a₁).trans (h a₂).symm)
  obtain ⟨b₀,hb₀⟩ := hB
  obtain ⟨s,hsc,hsp,hsEF,houtB,hinB,hbound⟩ := exists_agent_reference_menu u b₀ T σ H₂ hu hnn
    (by dsimp [T]; positivity) hs sep (Nat.le_ceil _)
  let x (i : A) := (if i = a then pool else Pi.single g d) + pay i
  let V (i : A) := x i + s i
  let B := {i | u i = u b₀}
  let C := S.erase z
  have hgc : g ∈ C := Finset.mem_erase.mpr ⟨hne,hg⟩
  have hzc : z ∉ C := Finset.notMem_erase _ _
  let Y (i : A) := merge C m g (V i)
  have value (i j : A) : util (w i) (Y j) = util (w i) (x j) + util (u i) (s j) := by
    rw [show Y j = merge C m g (V j) from rfl,
      merge_value C m hgc _ (fun h hh => common i h (Finset.mem_of_mem_erase hh) (Finset.ne_of_mem_erase hh)),
      show V j = x j+s j from rfl,util_add]
    congr 1; apply Finset.sum_congr rfl; intro h _
    by_cases hh : h ∈ S
    · rw [heq i h hh]
    · have h0 : s j h = 0 := by by_contra hn; simpa [hout j h hh] using hsp j h (Nat.pos_of_ne_zero hn)
      simp [h0]
  have Ye (i h) (hh : h ≠ g) (hC : h ∉ C) : Y i h = x i h + s i h := by simp [Y,merge,hh,hC,V]
  have Yz (i) : Y i z = pay i z + s i z := by
    rw [Ye i z hne.symm hzc]
    by_cases hi : i = a <;> simp [x,hi,pool,Pi.single_eq_of_ne hne.symm]
  have same (i j) (h : u i = u j) :
      util (w i) (Y j) - util (w i) (Y i) = util (w i) (x j) - util (w i) (x i) := by
    rw [value,value,hsc i j h]; ring
  have cross (i j) (h : u i ≠ u j) : util (w i) (Y j) ≤ util (w i) (Y i) := by
    rw [value,value]; exact add_le_add (hcross i j h) (hsEF i j)
  have hsafe : Safe w g z Y := by
    intro i j h hdel
    by_cases hc : u i = u j
    · suffices hh : util (w i) (Y j) - util (w i) (Y i) ≤ w i h by linarith
      rw [same i j hc]
      rcases hdel with old | hhg | ⟨hhz,hpz⟩
      · by_cases eqg : h = g
        · subst h; exact hmargin i j hc g hg (hcoin i)
        have hnot : h ∉ C := by intro hh; simp [Y,merge,eqg,hh] at old
        rw [Ye _ _ eqg hnot] at old
        by_cases hx : 0 < x j h
        · linarith [hefx i j h hx]
        · have hsp' : 0 < u j h := hsp j h (by omega)
          have hmem : h ∈ S := by by_contra hn; simp [hout _ _ hn] at hsp'
          exact hmargin i j hc h hmem (by simpa [heq i h hmem,hc] using hsp')
      · subst h; exact hmargin i j hc g hg (hcoin i)
      · subst h; exact hmargin i j hc z hz (by simpa only [heq j z hz,heq i z hz,hc] using hpz)
    · linarith [cross i j hc,hw i h]
  have sameB (i j) (hi : i ∈ B) (hj : j ∈ B) : Y i = Y j := by
    have he : u i = u j := hi.trans hj.symm
    have hia : i ≠ a := by rintro rfl; exact hb₀ hi.symm
    have hja : j ≠ a := by rintro rfl; exact hb₀ hj.symm
    have hne' : u i ≠ u a := fun hh => hb₀ (hi.symm.trans hh)
    simp [Y,V,x,hia,hja,hident i j he hne',hsc i j he]
  have other (h : G) (hg' : h ≠ g) (hz' : h ≠ z) : ∑ i,Y i h = F h := by
    by_cases hh : h ∈ S
    · have mem : h ∈ C := Finset.mem_erase.mpr ⟨hz',hh⟩
      simp [Y,merge,hg',mem,hF h hh hz']
    · have hnp (i) : pay i h = 0 := by by_contra hn; exact hh (hpaypos i h (Nat.pos_of_ne_zero hn)).1
      have hns (i) : s i h = 0 := by by_contra hn; simpa [hout i h hh] using hsp i h (Nat.pos_of_ne_zero hn)
      have ha' (i) : Y i h = if i = a then F h else 0 := by
        have hnC : h ∉ C := fun hp => hh (Finset.mem_of_mem_erase hp)
        rw [Ye _ _ hg' hnC]
        by_cases hi : i = a <;> simp [x,hi,hnp,hns,pool,hz',Pi.single_eq_of_ne hg']
      simp [ha']
  apply eventual_efx_on_slice
  intro r
  apply finish_residues w hw g z hne F B ⟨b₀,rfl⟩ (w b₀ g) (w b₀ z) b
    (hcoin _) (hw _ _) (fun h => ratio b₀ g z hg hz h) (ratio b₀ z g hz hg (hcoin b₀))
    (fun i hi => by simp [heq _ _ hg,heq _ _ hz,show u i = u b₀ from hi])
    (fun i => ⟨by rw [heq i g hg]; exact (abs_le.mp (abs_coord_le_one_of_dot_self_eq_one (hu i) g)).2,
      by rw [heq i z hz]; exact (abs_le.mp (abs_coord_le_one_of_dot_self_eq_one (hu i) z)).2⟩)
    hpos Y hsafe (fun i hi j hj => sameB i j hi hj) ?_ ?_ ?_ ?_ other r
  · intro i hi h hhold
    by_cases hg' : h = g
    · exact Or.inl hg'
    by_cases hz' : h = z
    · subst h
      rw [Yz] at hhold
      have hp : 0 < u i z := by
        by_cases h : 0 < pay i z
        · exact (hpaypos _ _ h).2
        · exact hsp _ _ (by omega)
      exact Or.inr ⟨rfl,by simpa [heq b₀ z hz,show u i = u b₀ from hi] using hp⟩
    · exfalso
      by_cases hC : h ∈ C
      · simp [Y,merge,hg',hC] at hhold
      have hnot : h ∉ S := fun hm => hC (Finset.mem_erase.mpr ⟨hz',hm⟩)
      have hia : i ≠ a := by rintro rfl; exact hb₀ hi.symm
      have hzero : pay i h = 0 := by by_contra hn; exact hnot (hpaypos i h (Nat.pos_of_ne_zero hn)).1
      have hs0 : s i h = 0 := by by_contra hn; simpa [hout i h hnot] using hsp i h (Nat.pos_of_ne_zero hn)
      simpa [Ye i h hg' hC,x,hia,Pi.single_eq_of_ne hg',hzero,hs0] using hhold
  · intro i hi j hj; exact cross i j (fun h => hj (h.symm.trans hi))
  · intro i hi j hj
    have hdiff : u i ≠ u j := fun h => hi (h.trans hj)
    have hh := hinB i j hi hj
    rw [value,value]
    linarith [hcross i j hdiff]
  · have hstock : ∑ i,Y i z ≤ n*(2*H₁+b+2*H₂) := calc
      _ ≤ ∑ _ : A, (2*H₁+b+2*H₂) := Finset.sum_le_sum fun i _ => by rw [Yz]; exact Nat.add_le_add (hlim i z) (hbound i z)
      _ = _ := by simp [n]
    exact (Nat.add_le_add_right hstock _).trans ((reference_budget n b Fintype.card_pos hb hs hs1).trans hR)

end FairInventories.FixedType
