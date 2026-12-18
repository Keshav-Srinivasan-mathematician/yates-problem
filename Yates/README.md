# A minimal Turing degree without a strong minimal cover

**Does every minimal Turing degree have a strong minimal cover?**

No. There is a minimal Turing degree **a** with the cupping property. Given any **b** > **a**, some **c** < **b** satisfies **a** ∨ **c** = **b**. A strong minimal cover would require **c** ≤ **a**, making this join equal to **a**. This is the contradiction proved in `Cupping.noStrongCover`.

The degree can be chosen hyperimmune-free and low₂. More generally, for each **d** ≥ 0″ the construction gives a witness with **a**″ = **a** ∨ 0″ = **d**.

[**Yates.lean**](Yates.lean) is the entry point for Yates’ question. The statement of `Yates.yates_sets` uses only sets of natural numbers, zero-one characteristic functions and mathlib's `TuringReducible`. [**Yates/Further.lean**](Yates/Further.lean) states the stronger conclusions for one and the same degree. The core proof is self-contained relative to Lean and mathlib and does not import the supplement.

## Build and check

Use Lean **4.21.0** with its bundled Lake. The toolchain and package manifest pin the dependencies, including [mathlib v4.21.0](https://github.com/leanprover-community/mathlib4/tree/308445d7985027f538e281e18df29ca16ede2ba3). In the extracted directory containing `lakefile.toml`, run

```sh
lake exe cache get
lake build
lake env lean Check.lean
lake env lean CheckFurther.lean
lake env lean ReplayFurther.lean
lake env lean -s 131072 --run FromEmpty.lean
```

The first command obtains mathlib's build cache. A first build without local dependencies needs network access. For a quick check of the core alone, use `lake build +Yates` after obtaining mathlib and run [Check.lean](Check.lean) and [Replay.lean](Replay.lean) with `lake env lean`.

[CheckFurther.lean](CheckFurther.lean) prints the extended results and their axiom dependencies. [ReplayFurther.lean](ReplayFurther.lean) replays all 58 proof modules with the standard kernel. [FromEmpty.lean](FromEmpty.lean) starts with an empty kernel environment and follows the dependencies of selected theorems all the way into Lean and mathlib. It checks two independent specifications in [Audit/Expected.lean](Audit/Expected.lean) by requiring the proof terms to inhabit those types. See [Verification.md](Verification.md) for details, the optional Lean4Lean check and the limits of these tests.

## What is proved

| Declaration | Content |
| --- | --- |
| `Yates.yates_sets` | There exists a noncomputable set A of minimal degree with no strict upper bound B for which every C strictly below B reduces to A. |
| `Yates.yates` | There is an atom a in the Turing degrees of sets with no strong minimal cover. |
| `Yates.negative_answer` | The negation of the assertion that every atom has a strong minimal cover. |
| `Yates.main` | One atom is both hyperimmune-free and cuppable to every strictly higher degree. |
| `Yates.minimal_without_strong_minimal_cover` | The result on total numerical functions as representatives. |
| `Yates.exists_target` | A single legal assignment satisfying the six hypotheses of the tree argument exists. |

Mathlib's [TuringDegree](https://github.com/leanprover-community/mathlib4/blob/308445d7985027f538e281e18df29ca16ede2ba3/Mathlib/Computability/TuringDegree.lean) is defined on partial functions. The ordinary degrees in the question form its suborder of classes of total zero-one characteristic functions. [Degrees.lean](Yates/Degrees.lean) takes exactly this range as `Degree`. It proves that every total numerical function belongs to it by coding the graph as a set. The least element is the degree of the empty set, and the join is verified using pointwise pairing. The order predicate `IsAtom` comes from mathlib.

## The supplement

| Declaration | Conclusion |
| --- | --- |
| `prescribed_jump` | Each degree **d** ≥ 0″ is both the second jump of an example degree **a** and the join **a** ∨ 0″. |
| `low₂_counterexample` | A low₂ atom has no strong minimal cover. |
| `degreeJump_spec`, `greatestDomain_iff` | The jump is characterized as the greatest degree of a domain of a partial function recursive in the given oracle. |
| `SetForm.extended_sets` | The result with jump control, cupping and domination, stated directly on sets. |
| `Target.antichain` | Below each **b** > **a** there is an infinite antichain containing **a**. Any two distinct members join to **b**. |
| `Target.path_tt`, `Target.dense_paths`, `Target.only_path` | Comparable label paths are truth-table equivalent to the oracle. They are dense. An incomparable path computes no other path in that tree. |
| `Target.avoidance`, `Target.dnr`, `Target.fixedPointFree` | The witness computes a function eventually different from every partial computable function wherever defined, a diagonally nonrecursive function, and an index map changing the partial function computed. |
| `Target.not_basis`, `Target.branch` | There is a computable-in-**a** perfect tree without a pointed perfect subtree computable in **a**. Every perfect tree computable in **a** has a branch of degree **a**. |

## Reading the construction

1. Start at the end of [Paths.lean](Yates/Paths.lean) with `Target`, `Target.minimal` and `Target.cups`. These explain why the tree requirements suffice. [Degrees.lean](Yates/Degrees.lean) proves the join identity, hyperimmune-freeness and the translation to actual degrees.
2. [Stages.lean](Yates/Stages.lean) builds a nested sequence of conditions, parameterized by two density lemmas. [Bound.lean](Yates/Bound.lean) proves the bounding lemma. [Site.lean](Yates/Site.lean) and [Separate.lean](Yates/Separate.lean) prove the separation lemma and discharge both parameters.
3. [Grid.lean](Yates/Grid.lean) and [Condition.lean](Yates/Condition.lean) define the conditions. A closed class has room if it can realize every finite demand. [Batch.lean](Yates/Batch.lean) implements infinitely many disjoint refinements by computable searches.
4. [Trials.lean](Yates/Trials.lean), [Upgrade.lean](Yates/Upgrade.lean) and [Activate.lean](Yates/Activate.lean) prove the coding extension. If activation failed on every tail, suitably many disjoint failures could be combined into one admissible demand contradicting room. [Marker.lean](Yates/Marker.lean) excludes unwanted reductions from paths.
5. [Pull.lean](Yates/Pull.lean), [Cover.lean](Yates/Cover.lean), [Guides.lean](Yates/Guides.lean), [Blocks.lean](Yates/Blocks.lean), [Fresh.lean](Yates/Fresh.lean) and [Color.lean](Yates/Color.lean) implement the finite state machinery, including composition, homogenization and merging.
6. [Sparse.lean](Yates/Sparse.lean) proves the finite incidence lemma by a deterministic counting argument. [Levels.lean](Yates/Levels.lean) computes the alphabets and parameters. The incidence lemma is used to obtain a common path from pairwise intersection.
7. [Basic.lean](Yates/Basic.lean) through [Compact.lean](Yates/Compact.lean) develop computable encodings, finite simulations of mathlib's oracle programs, truth tables, compactness and effective recovery from a singleton fiber.

The [paper](../Yates-minimal-degree.pdf) follows the formal proof in its use of greedy selection and double counting in Section 2, disjoint trials in Section 7, and the four-color argument in Section 8. It treats finite-alphabet sequences and their binary codes interchangeably. The formalization works with total numerical functions and proves the passage to sets explicitly. Section 12 of the paper gives the correspondence between the sections and the Lean modules.

### Trees and the jump

[Antichain.lean](Yates/Antichain.lean) proves that two distinct paths recover the history together. [Avoidance.lean](Yates/Avoidance.lean) avoids incorrect guesses for initial segments of that history. [LabelTree.lean](Yates/LabelTree.lean) codes the label tree into a binary tree. [PathColor.lean](Yates/PathColor.lean) and [ColorDensity.lean](Yates/ColorDensity.lean) adapt the partial coloring argument in [Lewis, Lemma 2.5](https://lewis-pye.com/wp-content/uploads/2018/08/sgq2.pdf#page=3). The quantifiers on trees and paths are in [Trees.lean](Yates/Trees.lean).

[Universal.lean](Yates/Universal.lean) and [Jump.lean](Yates/Jump.lean) verify a uniform enumeration of oracle computations and the equivalence between totality and the second jump. [JumpSpecification.lean](Yates/JumpSpecification.lean) proves the domain characterization and many-one completeness directly with mathlib's partial oracle computations.

The proof of jump control searches for a full description of the next stage together with witnesses. Every individual program so described is computable. The second jump selects descriptions, using the validity checks in [Frame.lean](Yates/Frame.lean) and [StepTests.lean](Yates/StepTests.lean). A named free level stores the next bit of **d** before the stage advances. In [Run.lean](Yates/Run.lean), the computation with **d** decides totality in the final oracle. In the reverse direction the final oracle and 0″ can find that level, read the bit and repeat the very same selection.

## Questions addressed

Yates’ problem is [Question 12.11 in Kumar's notes](https://home.iitk.ac.in/~krashu/idc608.pdf#page=17). The two perfect-tree questions are [Lewis-Pye's Questions 12.2 and 12.3](https://lewis-pye.com/wp-content/uploads/2018/08/nd_cie.pdf#page=33). These sources provide the mathematical context. The machine-checked arguments are in the Lean sources.
