import Audit.Checker

/-!
# Recheck the finite-oracle formulation from an empty environment

In the Yates directory after building the project, run

    lake env lean --root=.. -o ../YatesOracle.olean ../YatesOracle.lean
    lake env lean -s 131072 --run ../CheckOracle.lean
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  searchPathRef.modify fun sp => sp ++ [(⟨".."⟩ : System.FilePath)]
  let src ← importModules #[{module := `YatesOracle}] {}
  let kernel : Crosscheck.Backend Kernel.Environment :=
    ⟨fun env d => env.addDeclCore 0 d (cancelTk? := none),
      fun env n => env.find? n⟩
  let env ← Crosscheck.check kernel (← mkEmptyEnvironment).toKernelEnv src
    [`FiniteOracle.counterexample, `FiniteOracle.reads_iff, `FiniteOracle.computable_iff,
     `FiniteOracle.witnesses, `FiniteOracle.Statement]
  Crosscheck.matchType kernel env `FiniteOracle.counterexample `FiniteOracle.Statement
