import FairInventories.StableLattice

namespace FairInventories.FullSupport
open StableEF

variable {C G : Type*} [Fintype G] [DecidableEq G]

noncomputable def settledBundle (M : G → ℕ) (B pool : C → G → ℕ) (c b : G)
    (X charge H shift : ℤ) (level face q : C → ℤ) (trade : C → G → ℤ) (i : C) : G → ℤ :=
  (fun z => (M z:ℤ)) + (fun z => (B i z:ℤ)) + (fun z => (pool i z:ℤ)) +
  Pi.single c (X+level i-face i-charge) + Pi.single b (q i-H+shift) +
  trade i - Pi.single b (∑ z,trade i z)

theorem intUtil_single (a : G → ℝ) (b : G) (m : ℤ) :
    intUtil a (Pi.single b m) = a b * m := by
  classical
  simp [intUtil,Pi.single_apply,mul_ite]

theorem settledBundle_value (a : C → G → ℝ) (h : C → ℝ) (M : G → ℕ)
    (B pool : C → G → ℕ) (c b : G) (X charge H shift : ℤ)
    (level face q : C → ℤ) (trade : C → G → ℤ)
    (hc : ∀ i,a i c = 1) (hb : ∀ i,a i b = h i) (i j : C) :
    intUtil (a i) (settledBundle M B pool c b X charge H shift level face q trade j) =
      util (a i) M + util (a i) (B j) + util (a i) (pool j) +
      (X+level j-face j-charge:ℤ) + h i*(q j-H+shift:ℤ) +
      ∑ z,(a i z-h i)*(trade j z:ℝ) := by
  unfold settledBundle
  simp only [intUtil_sub,intUtil_add,intUtil_natCast,intUtil_single,hc,hb,one_mul,
    Int.cast_add,Int.cast_sub,Int.cast_sum]
  simp only [intUtil,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

/-- Identity before applying the priced-bundle and coin-option preferences. -/
theorem settledBundle_gap_identity (a : C → G → ℝ) (h : C → ℝ) (M : G → ℕ)
    (B pool : C → G → ℕ) (c b : G) (X charge H shift : ℤ)
    (level face q : C → ℤ) (trade : C → G → ℤ) (α ℓ price : C → ℝ)
    (hh : ∀ i,0 < h i) (hc : ∀ i,a i c = 1) (hb : ∀ i,a i b = h i)
    (hp : ∀ i j,util (a i) (pool j) = h i*price j) (i j : C) :
    let score (j : C) := (q j:ℝ)+α j+ℓ j+price j
    intUtil (a i) (settledBundle M B pool c b X charge H shift level face q trade j) -
      intUtil (a i) (settledBundle M B pool c b X charge H shift level face q trade i) =
      ((util (a i) (B j)-(face j:ℝ)-h i*α j) -
        (util (a i) (B i)-(face i:ℝ)-h i*α i)) +
      h i*(((level j:ℝ)/h i-ℓ j)-((level i:ℝ)/h i-ℓ i)) +
      h i*(score j-score i+∑ z,(a i z/h i-1)*((trade j z:ℝ)-(trade i z:ℝ))) := by
  intro score
  rw [settledBundle_value a h M B pool c b X charge H shift level face q trade hc hb,
    settledBundle_value a h M B pool c b X charge H shift level face q trade hc hb,hp,hp]
  have tr : (∑ z,(a i z-h i)*(trade j z:ℝ)) - (∑ z,(a i z-h i)*(trade i z:ℝ)) =
      h i*(∑ z,(a i z/h i-1)*((trade j z:ℝ)-(trade i z:ℝ))) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _; field_simp [(hh i).ne'] <;> ring
  dsimp only [score]
  push_cast
  have hc₁ : h i*((level j:ℝ)/h i) = level j := mul_div_cancel₀ _ (hh i).ne'
  have hc₂ : h i*((level i:ℝ)/h i) = level i := mul_div_cancel₀ _ (hh i).ne'
  linear_combination tr - hc₁ + hc₂

theorem settledBundle_comparison (a : C → G → ℝ) (h : C → ℝ) (M : G → ℕ)
    (B pool : C → G → ℕ) (c b : G) (X charge H shift : ℤ)
    (level face q : C → ℤ) (trade : C → G → ℤ) (α ℓ price : C → ℝ)
    (hh : ∀ i,0 < h i) (hc : ∀ i,a i c = 1) (hb : ∀ i,a i b = h i)
    (hp : ∀ i j,util (a i) (pool j) = h i*price j)
    (pref : ∀ i j,util (a i) (B j)-(face j:ℝ)-h i*α j ≤ util (a i) (B i)-(face i:ℝ)-h i*α i)
    (option : ∀ i j,(level j:ℝ)/h i-ℓ j ≤ (level i:ℝ)/h i-ℓ i) (i j : C) :
    let score (j : C) := (q j:ℝ)+α j+ℓ j+price j
    intUtil (a i) (settledBundle M B pool c b X charge H shift level face q trade j) -
      intUtil (a i) (settledBundle M B pool c b X charge H shift level face q trade i) ≤
      h i*(score j-score i+∑ z,(a i z/h i-1)*((trade j z:ℝ)-(trade i z:ℝ))) := by
  rw [settledBundle_gap_identity a h M B pool c b X charge H shift level face q trade α ℓ price hh hc hb hp]
  have hopt := mul_le_mul_of_nonneg_left (option i j) (hh i).le
  linarith [pref i j]

theorem settledBundle_priced_deletion (a : C → G → ℝ) (h : C → ℝ) (M : G → ℕ)
    (B pool : C → G → ℕ) (c b : G) (X charge H shift : ℤ)
    (level face q : C → ℤ) (trade : C → G → ℤ) (α ℓ price : C → ℝ)
    (hh : ∀ i,0 < h i) (hc : ∀ i,a i c = 1) (hb : ∀ i,a i b = h i)
    (hp : ∀ i j,util (a i) (pool j) = h i*price j)
    (option : ∀ i j,(level j:ℝ)/h i-ℓ j ≤ (level i:ℝ)/h i-ℓ i)
    (i j : C) (z : G) (D : ℝ)
    (pref : util (a i) (B j)-(face j:ℝ)-h i*α j-a i z ≤
      util (a i) (B i)-(face i:ℝ)-h i*α i-h i*D) :
    let score (j : C) := (q j:ℝ)+α j+ℓ j+price j
    intUtil (a i) (settledBundle M B pool c b X charge H shift level face q trade j)-a i z -
      intUtil (a i) (settledBundle M B pool c b X charge H shift level face q trade i) ≤
      h i*(score j-score i+∑ z,(a i z/h i-1)*((trade j z:ℝ)-(trade i z:ℝ))-D) := by
  dsimp only
  have ident := settledBundle_gap_identity a h M B pool c b X charge H shift level face q trade α ℓ price hh hc hb hp i j
  dsimp only at ident
  have hopt := mul_le_mul_of_nonneg_left (option i j) (hh i).le
  nlinarith only [ident,pref,hopt]

/-- Local ledger conditions imply every physical deletion comparison, including
zero-price deletions on a bundle which the observer weakly prefers her own to. -/
theorem settledBundle_efx (a : C → G → ℝ) (h : C → ℝ) (M : G → ℕ)
    (B pool : C → G → ℕ) (c b : G) (X charge H shift : ℤ)
    (level face q : C → ℤ) (trade : C → G → ℤ) (α ℓ price error : C → ℝ)
    (hh : ∀ i,0 < h i) (hc : ∀ i,a i c = 1) (hb : ∀ i,a i b = h i)
    (ha : ∀ i z,0 ≤ a i z) (herr : ∀ i,0 ≤ error i)
    (hp : ∀ i j,util (a i) (pool j) = h i*price j)
    (pref : ∀ i j,util (a i) (B j)-(face j:ℝ)-h i*α j ≤ util (a i) (B i)-(face i:ℝ)-h i*α i)
    (option : ∀ i j,(level j:ℝ)/h i-ℓ j ≤ (level i:ℝ)/h i-ℓ i)
    (settle : ∀ i j,
      ((q j:ℝ)+α j+ℓ j+price j)-((q i:ℝ)+α i+ℓ i+price i)+
        (∑ z,(a i z/h i-1)*((trade j z:ℝ)-(trade i z:ℝ))) ≤ 1-error i)
    (deletions : ∀ i j z,
      0 < settledBundle M B pool c b X charge H shift level face q trade j z →
      h i*(1-error i) ≤ a i z ∨
      (util (a i) (B j)-(face j:ℝ)-h i*α j-a i z ≤
        util (a i) (B i)-(face i:ℝ)-h i*α i-h i) ∨
      h i*(((q j:ℝ)+α j+ℓ j+price j)-((q i:ℝ)+α i+ℓ i+price i)+
        (∑ z,(a i z/h i-1)*((trade j z:ℝ)-(trade i z:ℝ)))) ≤ a i z ∨
      intUtil (a i) (settledBundle M B pool c b X charge H shift level face q trade j) ≤
        intUtil (a i) (settledBundle M B pool c b X charge H shift level face q trade i)) :
    ∀ i j z,0 < settledBundle M B pool c b X charge H shift level face q trade j z →
      intUtil (a i) (settledBundle M B pool c b X charge H shift level face q trade j)-a i z ≤
      intUtil (a i) (settledBundle M B pool c b X charge H shift level face q trade i) := by
  intro i j z hz
  have hg := settledBundle_comparison a h M B pool c b X charge H shift level face q trade α ℓ price hh hc hb hp pref option i j
  dsimp only at hg
  have hbnd := mul_le_mul_of_nonneg_left (settle i j) (hh i).le
  rcases deletions i j z hz with hd | hd | hd | hd
  · linarith
  · have hs := settledBundle_priced_deletion a h M B pool c b X charge H shift level face q trade α ℓ price
      hh hc hb hp option i j z 1 (by simpa using hd)
    dsimp only at hs
    nlinarith only [hs,hbnd,mul_nonneg (hh i).le (herr i)]
  · linarith
  · linarith [ha i z]

end FairInventories.FullSupport
