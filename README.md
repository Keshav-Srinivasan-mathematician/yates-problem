# A minimal Turing degree without a strong minimal cover

**Keshav Srinivasan**  
Department of Mathematical Sciences, Yeshiva University

**Does every minimal Turing degree have a strong minimal cover?**

No. There is a minimal degree **a** such that for every **b** > **a**, some **c** < **b** is incomparable with **a** and satisfies **a** ∨ **c** = **b**. This excludes every possible strong minimal cover of **a**.

## Reading the result

- [Three-page guide](Yates-Lean-guide.pdf) gives the audited set statement, the argument and the verification commands.
- The [paper](Yates-minimal-degree.pdf) gives the construction and its consequences. Section 12 relates the proof to the Lean modules and explains how to reproduce the checks. The [LaTeX source](Yates-minimal-degree.tex) includes the bibliography. The [project guide](Yates/README.md) describes the main declarations. The machine checks apply to the Lean statements and proofs.
- [Yates.lean](Yates/Yates.lean) proves the main theorem on degrees and on sets. The [independent specification](Yates/Audit/Expected.lean) uses mathlib’s Turing reducibility on ordinary total characteristic functions.
- [Further.lean](Yates/Yates/Further.lean) gives a hyperimmune-free example with **a**″ = **a** ∨ 0″ = **d** for every prescribed **d** ≥ 0″. It includes the low₂ case and the additional tree consequences.

## Running the checks

With Lean 4.21.0 and Lake, start here and run the following commands. The first Lake command obtains mathlib’s cache. Internet access is needed on a new installation.

```sh
cd Yates
lake exe cache get
lake build
lake env lean Check.lean
lake env lean CheckFurther.lean
lake env lean ReplayFurther.lean
lake env lean -s 131072 --run FromEmpty.lean
```

[Verification.md](Yates/Verification.md) describes the empty-environment checks and the optional Lean4Lean implementation. [Verification-log.txt](Verification-log.txt) records the tested revisions and compiler output. The verification uses only `propext`, `Classical.choice` and `Quot.sound`. No external peer review is claimed.

## Two more ways to check the proof

The following commands also run from the `Yates` subdirectory.

**Single file.** [YatesFull.lean](YatesFull.lean) combines the entire construction and the additional results in one source file. It imports mathlib modules only. Do not import the single-file and modular versions into one Lean environment, since they define the same names.

```sh
lake env lean -DwarningAsError=true ../YatesFull.lean
```

**Finite oracle strings.** [YatesOracle.lean](YatesOracle.lean) gives another statement of the answer using only ordinary computable functions operating on finite lists. A positive answer must persist when more oracle bits are supplied. `FiniteOracle.reads_iff` proves equivalence to mathlib’s relation for all pairs of sets. `FiniteOracle.witnesses` gives the incomparable witness for each proposed cover, spelling out the universal property of the join. This formulation uses the same construction and imports the core proof.

```sh
lake env lean --root=.. -o ../YatesOracle.olean ../YatesOracle.lean
lake env lean -s 131072 --run ../CheckOracle.lean
```

The last command rechecks the finite-oracle results and their dependencies in an empty environment with the standard Lean kernel. The driver is [CheckOracle.lean](CheckOracle.lean).

## Contents and integrity

The Lean sources and build manifests in `Yates` come from the project identified by the first checksum on page 3 of the guide. The checksum of `YatesFull.lean` also appears in Section 12 of the paper. [SHA256SUMS](SHA256SUMS) lists the hash of every other distributed file in this bundle. No compiled files or local dependency overrides are required in the archive.

## AI disclosure

The author used OpenAI’s GPT-6.3 Astra in developing the mathematical proof, generating the Lean formalization, and drafting and revising the paper.
