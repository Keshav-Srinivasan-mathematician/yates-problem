import Audit.Checker
import Lean4Lean.Environment

/-! Optional second implementation. Requires the Lean4Lean library. -/
open Lean

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["core"] do
    throw <| IO.userError "Expected no argument, or core"
  let library : Crosscheck.Backend Kernel.Environment :=
    ⟨fun env d => Lean4Lean.addDecl env d true, fun env n => env.find? n⟩
  Crosscheck.run library (Kernel.Environment.empty `Verification) (args == ["core"])
