# Fair Inventories in Lean

Lean 4 formalization accompanying **Which Goods Must Be Abundant to Guarantee Fair Division?** by Xuyang Peng.

The formalization covers Theorems 1.1, 1.3, 2.1 and 3.1, the five-agent example in the introduction, and Section 4, including its algorithms for real algebraic input.

## Build

Install [elan](https://github.com/leanprover/elan), then run:

```sh
git clone https://github.com/Galuisss/fair-inventories-lean.git
cd fair-inventories-lean
lake exe cache get
lake build
```

The Lean toolchain is pinned in `lean-toolchain`; mathlib and its dependencies are pinned in `lake-manifest.json`. The aggregate entry point is [FairInventories.lean](FairInventories.lean).

## Theorem index

All names below are relative to the namespace `FairInventories`.

| Paper | Lean entry points | Scope |
| --- | --- | --- |
| Theorem 1.1 | [StableDivisible](FairInventories/StableDivisible.lean): `StableEF.feasible_divisible` | Explicit threshold on gcd-divisible stocks, complete EF and identical bundles within each group; signed real valuations. |
| Theorem 1.3 | [StableDisposal](FairInventories/StableDisposal.lean): `StableEF.stable_inventory_and_disposal` | Stable inventory lattice, coordinate periods and optimal disposal. |
| Theorem 2.1 | [Projection](FairInventories/Projection.lean): `RichCriterion.nonzero_projection`; [RichZero](FairInventories/RichZero.lean): `sufficientEF_iff_zero_projection` | Both branches of the characterization of prescribed EF-sufficient sets. |
| Five-agent example | [FiveAgents](FairInventories/FiveAgents.lean): `FiveAgents.example_all_types` | For every number of types at least two, a positive five-agent profile for which precisely the full set of types suffices for EF. |
| Theorem 3.1, full support | [FullTheorem](FairInventories/FullTheorem.lean): `FullSupport.feasibleEFX_of_fullSupportThreshold`, `FullSupport.full_support_sufficient` | Complete EFX at the explicit threshold, including the full-support price qualification and both polynomial stock bounds. |
| Theorem 3.1, mixed support | [MixedGeneral](FairInventories/MixedGeneral.lean): `feasibleEFX_mixed_coin`, `mixed_coin_threshold`, `mixed_type_sufficient` | The explicit mixed-support threshold and its polynomial bound, uniformly over all other stocks. |
| Theorem 3.1, one positive valuer | [MixedSingle](FairInventories/MixedSingle.lean): `feasibleEFX_single_positive_coin`, `single_positive_coin_threshold` | The sharper threshold for a unique positive valuer of the abundant type. |
| Theorem 3.1, existence | [FullTheorem](FairInventories/FullTheorem.lean): `exists_sufficient_EFX_type` | Every finite nonnegative additive profile with at least one agent and one type has an EFX-sufficient type. |
| Theorem 4.1 | [Basis](FairInventories/Basis.lean): `basisEF_finite`, `feasibleEF_iff_basis`, `minimumDiscard_eq_basis` | EF finite basis and the disposal formula at every inventory. |
| Theorem 4.1, algebraic algorithm | [EffectiveAlgebraicBasis](FairInventories/EffectiveAlgebraicBasis.lean): `EffectiveBasis.AlgebraicInput.computeInventoryBasisWithWitnesses` | Compute the basis and a complete allocation witnessing each basis point. |
| Lemma 4.2 | [EffectiveLocalSlice](FairInventories/EffectiveLocalSlice.lean): `EffectiveBasis.local_signed_test_at_large`, `EffectiveBasis.local_signed_test_iff_somewhere` | The local signed EF test, its large-stock equivalence and existence on a fixed slice and residue. |
| Theorem 4.3 | [MixedSemilinear](FairInventories/MixedSemilinear.lean): `feasibleEFX_semilinear`; [SectionFour](FairInventories/SectionFour.lean): `physical_unit_on_failing_slice` | Semilinearity of feasible and infeasible stocks for arbitrary nonnegative real valuations, and physical-unit localization on failing slices. |
| Theorem 4.4 | [SectionFour](FairInventories/SectionFour.lean): `FixedType.explicit_singleton_finite_criterion` | The finite singleton test with the paper's explicit box, including the two-coordinate costs for irrational column multiples. |
| Corollary 4.5 | [SectionFour](FairInventories/SectionFour.lean): `UnitTests.prescribed_set_singleton_criterion` | The prescribed-set characterization, with divisor and denomination-gcd corollaries. |
| Section 4, algebraic algorithms | [AlgebraicInventories](FairInventories/AlgebraicInventories.lean): `Effective.rootFormula`, `Effective.rootThreshold`, `Effective.rootThreshold_spec` | Compute a Presburger description, decide sufficiency of a prescribed set, and compute its least common stock threshold. |

## Definitions and algebraic input

[Basic.lean](FairInventories/Basic.lean) defines complete allocations, EF, EFX and sufficient type sets. Complete allocations use exactly the given inventory of each type. EFX tests deletion of every physical good in a compared bundle, including goods worth zero to the observer.

The EF inventory and finite-basis theorems allow signed real valuations. The type-selection results and EFX theorems use nonnegative valuations. The algebraic algorithms represent entries in a common ordered real number field by rational polynomials and an isolating interval for a primitive element. The implementation supplies exact field operations, comparisons, rational recognition and integer linear decision procedures.

`rootThreshold` returns `none` exactly when the selected set is insufficient, and `some M` exactly when `M` is its least common stock threshold. Empty selected sets and globally valueless types are included in this specification.

## License

Copyright 2026 Xuyang Peng. Released under the [Apache License 2.0](LICENSE). Lean and mathlib are installed as dependencies through Lake and retain their upstream licenses.
