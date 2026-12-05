import FairInventories.FullPool
import FairInventories.FullPricedTrades

namespace FairInventories

namespace FullSupport

theorem pool_settlement {A Z T : Type*} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype Z]
    (d : A → Z → ℝ) (score : A → ℝ) (error : Z → ℝ) (price : T → ℝ) (pool : List T)
    (hspan : ∀ i j, score j ≤ score i + 1)
    (herror : ∀ i z, |d i z| ≤ error z) (hE : (∑ z, error z) ≤ 1 / 64)
    (hprice : ∀ g ∈ pool, 0 ≤ price g ∧ price g ≤ 1)
    (horder : pool.Pairwise fun g g' => price g' ≤ price g) :
    ∃ (trade : A → Z → ℤ) (alloc : A → Multiset T),
      (∑ i, alloc i) = (pool : Multiset T) ∧
      (∀ z, ∑ i, trade i z = 0) ∧ (∀ i z, |trade i z| ≤ 5) ∧
      (∀ i j, (score j + (alloc j |>.map price |>.sum)) -
        (score i + (alloc i |>.map price |>.sum)) +
        (∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ))) ≤ 1 - deviation d i) ∧
      (∀ i j g, g ∈ alloc j →
        (score j + (alloc j |>.map price |>.sum)) -
        (score i + (alloc i |>.map price |>.sum)) +
        (∑ z, d i z * ((trade j z : ℝ) - (trade i z : ℝ))) ≤ price g) := by
  classical
  let E := ∑ z, error z
  change E ≤ 1 / 64 at hE
  have he (i : A) : deviation d i ≤ E := Finset.sum_le_sum fun z _ => herror i z
  have he0 (i : A) := deviation_nonneg d i
  obtain ⟨x, old, htrace⟩ := GreedyTrace.exists price score pool
  have hmapprice : ∀ p ∈ pool.map price, 0 ≤ p ∧ p ≤ 1 := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
    exact hprice g hg
  have hxspan := htrace.toRun.spread_bound hmapprice (fun i j => hspan j i)
  obtain ⟨w, hw⟩ := Finite.exists_min x
  let I := Finset.univ.filter fun i => x i ≤ x w + 1 / 4
  have hI : I.Nonempty := ⟨w, by simp [I]⟩
  have hmem (i : A) : i ∈ I ↔ x i ≤ x w + 1 / 4 := by simp [I]
  obtain ⟨trade, binary, charge, hsum, hbound, hbinary, hcharge0, hchargeE, hpriced, hcross, hledger⟩ :=
    priced_trades d I hI error (fun i _ z => herror i z)
  have hcharge (i : A) (hi : x i ≤ x w + 1 / 4) : 0 ≤ charge i ∧ charge i ≤ E :=
    ⟨hcharge0 i, hchargeE i ((hmem i).mpr hi)⟩
  obtain ⟨y, alloc, hstock, hscore, hhigh, hlow, hitem⟩ :=
    redistribute_low_pool price score x pool old htrace w hw horder
      (fun g hg => (hprice g hg).1) charge hcharge
  let physical (i : A) := score i + (alloc i |>.map price |>.sum)
  let gap (i j : A) := physical j - physical i +
    baseGap d (fun a => a ∈ I) i j + binaryGap d binary i j
  have hylow (i : A) (hi : i ∈ I) : physical i + charge i = y i := by
    have hy := hscore i
    rw [ite_eq_left ((hmem i).mp hi)] at hy
    exact hy.symm
  have hxhigh (i : A) (hi : i ∉ I) : physical i = x i := by
    have hn : ¬x i ≤ x w + 1 / 4 := by simpa only [← hmem i] using hi
    have hy := hscore i
    rw [ite_eq_right hn, add_zero] at hy
    exact hy.symm.trans (hhigh i hn).2
  have hraw (i j : A) : gap i j ≤
      if i ∈ I then
        if j ∈ I then y j - y i else x j - y i - deviation d i
      else
        if j ∈ I then y j - x i + 3 * deviation d i else x j - x i + deviation d i := by
    have h := settlement_gap_cases d binary (fun a => a ∈ I) physical charge (fun _ => 0)
      hbinary hcharge0 (fun a b ha hb => by simpa using hpriced a ha b hb)
      (fun a b ha _ => hcross a ha b) i j
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · simpa only [gap, hi, hj, reduceIte, add_zero, hylow i hi, hylow j hj] using h
    · simpa only [gap, hi, hj, reduceIte, hylow i hi, hxhigh j hj] using h
    · simpa only [gap, hi, hj, reduceIte, hylow j hj, hxhigh i hi] using h
    · simpa only [gap, hi, hj, reduceIte, hxhigh i hi, hxhigh j hj] using h
  have hordinary (i j : A) : gap i j ≤ 1 - deviation d i := by
    have h := hraw i j
    have hei := he i
    have hzero := he0 i
    have hsj := hxspan j w
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · simp only [hi, hj, reduceIte] at h
      have hyi := hlow i ((hmem i).mp hi)
      have hyj := hlow j ((hmem j).mp hj)
      linarith
    · simp only [hi, hj, reduceIte] at h
      have hyi := hlow i ((hmem i).mp hi)
      linarith
    · simp only [hi, hj, reduceIte] at h
      have hyj := hlow j ((hmem j).mp hj)
      have hxi : ¬x i ≤ x w + 1 / 4 := by simpa only [← hmem i] using hi
      linarith
    · simp only [hi, hj, reduceIte] at h
      have hxi : ¬x i ≤ x w + 1 / 4 := by simpa only [← hmem i] using hi
      linarith
  have hdeleted (i j : A) (g : T) (hg : g ∈ alloc j) : gap i j ≤ price g := by
    have h := hraw i j
    have hei := he i
    have hzero := he0 i
    have hdel := hitem j g hg
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
    · simp only [hi, hj, reduceIte] at h
      have hcheap := (hdel.1 ((hmem j).mp hj)).1 i ((hmem i).mp hi)
      linarith
    · simp only [hi, hj, reduceIte] at h
      have hyi := hlow i ((hmem i).mp hi)
      have hjn : ¬x j ≤ x w + 1 / 4 := by simpa only [← hmem j] using hj
      have hcheap := hdel.2 hjn
      have hyj := (hhigh j hjn).2
      linarith
    · simp only [hi, hj, reduceIte] at h
      have hcheap := (hdel.1 ((hmem j).mp hj)).2
      have hxi : ¬x i ≤ x w + 1 / 4 := by simpa only [← hmem i] using hi
      linarith
    · simp only [hi, hj, reduceIte] at h
      have hjn : ¬x j ≤ x w + 1 / 4 := by simpa only [← hmem j] using hj
      have hcheap := hdel.2 hjn
      have hyj := (hhigh j hjn).2
      have hxi : ¬x i ≤ x w + 1 / 4 := by simpa only [← hmem i] using hi
      linarith
  refine ⟨trade, alloc, hstock.trans htrace.stock, hsum, hbound, ?_, ?_⟩
  · intro i j
    rw [hledger]
    change physical j - physical i + (baseGap d (fun a => a ∈ I) i j + binaryGap d binary i j) ≤ _
    linarith [hordinary i j]
  · intro i j g hg
    rw [hledger]
    change physical j - physical i + (baseGap d (fun a => a ∈ I) i j + binaryGap d binary i j) ≤ _
    linarith [hdeleted i j g hg]

end FullSupport

end FairInventories
