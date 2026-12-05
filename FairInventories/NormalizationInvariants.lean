import FairInventories.FiniteTests
import FairInventories.NonproportionalBound

namespace FairInventories.UnitTests

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A]

theorem commonMultiple_scale (v : A → G → ℝ) (s : A → ℝ) (hs : ∀ i,s i ≠ 0) (c z : G) (q : ℕ) :
    CommonMultiple (fun i z => s i*v i z) c z q ↔ CommonMultiple v c z q := by
  unfold CommonMultiple
  apply and_congr_right; intro _
  apply exists_congr; intro p
  apply and_congr_right; intro _
  have hf (i) : (q:ℝ)*(s i*v i z)=(p:ℝ)*(s i*v i c) ↔ (q:ℝ)*v i z=(p:ℝ)*v i c := by
    convert mul_right_inj' (hs i) (b := (q:ℝ)*v i z) (c := (p:ℝ)*v i c) using 1 <;> ring
  simp_rw [hf]

theorem commensurate_scale (v : A → G → ℝ) (s : A → ℝ) (hs : ∀ i,s i ≠ 0) (c z : G) :
    Commensurate (fun i z => s i*v i z) c z ↔ Commensurate v c z := by
  unfold Commensurate; simp_rw [commonMultiple_scale v s hs]

theorem divides_scale (v : A → G → ℝ) (s : A → ℝ) (hs : ∀ i,s i ≠ 0) (c z : G) :
    Divides (fun i z => s i*v i z) c z ↔ Divides v c z := by
  unfold Divides
  apply exists_congr; intro p
  apply and_congr_right; intro _
  have hf (i) : s i*v i z=(p:ℝ)*(s i*v i c) ↔ v i z=(p:ℝ)*v i c := by
    convert mul_right_inj' (hs i) (b := v i z) (c := (p:ℝ)*v i c) using 1 <;> ring
  simp_rw [hf]

theorem denominator_scale (v : A → G → ℝ) (s : A → ℝ) (hs : ∀ i,s i ≠ 0) (c z : G) :
    den (fun i z => s i*v i z) c z = den v c z := by
  classical
  unfold den
  simp_rw [commensurate_scale v s hs]
  split
  · congr 1
    funext q; exact propext (commonMultiple_scale v s hs c z q)
  · rfl

theorem units_scale (v : A → G → ℝ) (s : A → ℝ) (hs : ∀ i,s i ≠ 0) (c : G) :
    inUnits (fun i z => s i*v i z) c = inUnits v c := by
  funext i z; unfold inUnits
  by_cases hc : v i c = 0
  · simp [hc]
  · field_simp [hs i,hc]

theorem tests_scale [DecidableEq G] (v : A → G → ℝ) (s : A → ℝ) (hs : ∀ i,s i ≠ 0) (D : ℕ) (g : G) :
    Pass (fun i z => s i*v i z) D g ↔ Pass v D g := by
  unfold Pass
  simp only [units_scale v s hs]
  have hf (z) : stockLimit D (fun i z => s i*v i z) g z=stockLimit D v g z := by
    unfold stockLimit
    rw [commensurate_scale v s hs g z]
    simp only [denominator_scale v s hs]
  simp_rw [hf]

end FairInventories.UnitTests

namespace FairInventories.FixedType

variable {A G : Type*} [Fintype A] [Fintype G] [Nonempty A]

theorem ray_scale (v : A → G → ℝ) (s : A → ℝ) (hs : ∀ i,s i ≠ 0) (c z : G) :
    OnRay (fun i z => s i*v i z) c z ↔ OnRay v c z := by
  unfold OnRay
  apply exists_congr; intro p
  apply and_congr_right; intro _
  have hf (i) : s i*v i z=p*(s i*v i c) ↔ v i z=p*v i c := by
    convert mul_right_inj' (hs i) (b := v i z) (c := p*v i c) using 1 <;> ring
  simp_rw [hf]

end FairInventories.FixedType
