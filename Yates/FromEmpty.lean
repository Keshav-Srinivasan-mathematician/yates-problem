import Audit.Checker

/-! Recheck from scratch with the ordinary Lean kernel. -/
open Lean

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["core"] do
    throw <| IO.userError "Expected no argument, or core"
  let kernel : Crosscheck.Backend Kernel.Environment :=
    ⟨fun env d => env.addDeclCore 0 d (cancelTk? := none),
      fun env n => env.find? n⟩
  Crosscheck.run kernel (← mkEmptyEnvironment).toKernelEnv (args == ["core"])
