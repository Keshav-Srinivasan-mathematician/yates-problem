# Checking the statements and the proofs

The key test is whether the proof establishes the usual assertion about sets of natural numbers. The short file [Audit/Expected.lean](Audit/Expected.lean) gives the specifications without importing any proof module from this project. Only `Mathlib.Computability.TuringDegree` is imported there.

## Reading the set statement

For a set *A*, the oracle is its total characteristic function, with values 1 for membership and 0 otherwise. Each value is wrapped in `Part.some` because mathlib also permits partial oracles. Write *X* ≤ *A* for reducibility of those two functions.

1. *A* ≰ ∅ excludes the computable degree.
2. For each *X* ≤ *A*, either *X* ≤ ∅ or *A* ≤ *X*. This is minimality.
3. There is no *B* with *A* ≤ *B* and *B* ≰ *A* such that, for every *X* ≤ *B* with *B* ≰ *X*, one has *X* ≤ *A*. This excludes precisely the strong minimal covers.

In the stronger specification, `jumpOf A B` says the degree of *B* is the greatest degree of a domain of a partial function recursive in *A*. The existence clause requires a domain actually realizing that degree. `isJoin` is the least-upper-bound property. The rest of the assertion says that the witness is hyperimmune-free, cups to each higher degree, and permits the prescribed double jump and join. It also proves that every *A* has a jump representative.

## Standard checks

After the build described in [README.md](README.md), run these commands in the project directory.

```sh
lake env lean Check.lean
lake env lean CheckFurther.lean
lake env lean Replay.lean
lake env lean ReplayFurther.lean
lake env lean -s 131072 --run FromEmpty.lean core
lake env lean -s 131072 --run FromEmpty.lean
```

The first pair prints the theorem types and dependencies on axioms. The next pair imports mathlib and the replay utilities, reads the project's compiled modules as data, and resubmits all safe declarations to Lean's kernel with `Lean.Environment.replay`. These scripts reject new axioms, unexpected dependencies and partial definitions. Compiler-generated unsafe runtime helpers are excluded. A declaration requiring one of those omitted helpers would fail in the replay environment.

The last pair uses [Audit/Checker.lean](Audit/Checker.lean). The source of the proof terms and the environment in which they are checked are separate. The checking environment begins empty, with no imported mathlib facts. Starting from the target list at the end of that file, the driver follows dependencies through Lean, mathlib and the proof modules. For each inductive family the backend creates the constructors and recursors. Quotients are installed as a primitive block. The driver allows only the three axioms listed below. The standard implementation in [FromEmpty.lean](FromEmpty.lean) calls `Lean.Kernel.Environment.addDeclCore`.

For the final comparison the driver submits a fresh theorem whose type is the separately specified proposition and whose proof term is just the project's theorem name. For example, the first comparison asks the kernel to accept the equivalent of

```lean
theorem verified : Audit.statement := Yates.yates_sets
```

The extended run also requires `Yates.SetForm.extended_sets` to prove `Audit.stronger`.

## Optional second implementation

[SecondKernel.lean](SecondKernel.lean) repeats the empty-environment test with [Lean4Lean](https://github.com/digama0/lean4lean/tree/143d58a3e14e1e5e344fd1a18ee506329b48c307). The optional Lake package pins the library and uses the same Batteries revision as mathlib. It is separate from the proof project. It is unnecessary for the standard checks.

After building the main project, build the library in the subdirectory.

```sh
cd optional
lake build Lean4Lean
cd ..
```

In a POSIX shell use

```sh
LEAN_PATH="$PWD/optional/.lake/packages/lean4lean/.lake/build/lib/lean" \
  lake env lean -s 131072 --run SecondKernel.lean
```

In PowerShell use

```powershell
$previous = $env:LEAN_PATH
try {
  $env:LEAN_PATH = (Resolve-Path 'optional/.lake/packages/lean4lean/.lake/build/lib/lean').Path
  lake env lean -s 131072 --run SecondKernel.lean
} finally {
  $env:LEAN_PATH = $previous
}
```

The [library's authors](https://github.com/digama0/lean4lean/blob/143d58a3e14e1e5e344fd1a18ee506329b48c307/README.md) explain that its implementation derives from Lean's C++ kernel. The two checks share algorithms, term loading and the traversal driver. They can share bugs.

## Recorded results

| Test | Result |
| --- | --- |
| Lean 4.21.0 and mathlib 308445d7 | Clean build passed with warnings treated as errors |
| Replay of the core proof | 1,790 declarations from 30 project modules |
| Replay including the supplement | 2,545 declarations from 58 project modules |
| Axioms across the replayed project declarations | `propext`, `Classical.choice`, `Quot.sound` |
| Standard kernel, empty environment | 7,927 declaration groups for the core targets and 8,767 for the extended targets |
| Lean4Lean library, empty environment | 8,767 declaration groups for the extended targets |
| Required type comparisons | Both passed |

A declaration group is a single insertion into the checking environment, which may introduce several constants. The empty-environment counts include transitive dependencies and specifications. The replay counts cover the project modules only.

The tests used pinned local copies of mathlib and its dependencies on Windows. The Lean4Lean library was also tested in its own Lake project. As controls, a copy with the last reduction reversed in the main specification and a copy with the last jump reversed in the stronger specification were rejected. These control changes are absent from the distributed files.

An additional experiment with the Lean 4.36 distribution's `con-leche` executable stopped at the Lean 4.21 definition of `Nat.ble`, before the proof checks. It reported an unsupported structural natural-number operation. No success is claimed for that checker.

The tests establish machine acceptance of the stated formal propositions. Mathematical interpretation, the suitability of the chosen definitions and any claim of priority remain matters for human review.
