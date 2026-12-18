import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Countable.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring
import Mathlib.Order.Atoms
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
# Standalone kernel replay

This file imports no Yates module. After building the library, use
`lake env lean ReplayFurther.lean` in a fresh process. The specification below
is expressed before reading any of the project's proof data.
-/

set_option autoImplicit false
open Classical

namespace Audit

/-- Ordinary set reducibility via total zero-one characteristic functions. -/
def reduces (A B : Set ℕ) : Prop :=
  TuringReducible (fun n => Part.some (if n ∈ A then 1 else 0))
    (fun n => Part.some (if n ∈ B then 1 else 0))

/-- A noncomputable set of minimal degree such that no strictly higher
degree has exactly its lower cone as the set of strict predecessors. -/
def statement : Prop :=
  ∃ A : Set ℕ, ¬ reduces A ∅ ∧
    (∀ X, reduces X A → reduces X ∅ ∨ reduces A X) ∧
    ¬ ∃ B, reduces A B ∧ ¬ reduces B A ∧
      ∀ X, reduces X B → ¬ reduces B X → reduces X A

/-- A jump is represented by a greatest degree of a c.e. domain relative
to the given set. Any set representative of that greatest degree works. -/
def jumpOf (A B : Set ℕ) : Prop :=
  (∃ f : ℕ →. ℕ, TuringReducible f (fun n => Part.some (if n ∈ A then 1 else 0)) ∧
     reduces {n | (f n).Dom} B ∧ reduces B {n | (f n).Dom}) ∧
  ∀ f : ℕ →. ℕ, TuringReducible f (fun n => Part.some (if n ∈ A then 1 else 0)) →
    reduces {n | (f n).Dom} B

def isJoin (A B C : Set ℕ) : Prop :=
  reduces A C ∧ reduces B C ∧ ∀ D, reduces A D → reduces B D → reduces C D

/-- Fully expanded with respect to the project. Read U and V as the
first and second jumps of the empty set, and W as the jump of A. -/
def stronger : Prop :=
  (∀ A, ∃ B, jumpOf A B) ∧
  ∀ U V D, jumpOf ∅ U → jumpOf U V → reduces V D →
    ∃ A W : Set ℕ,
      (¬ reduces A ∅ ∧ ∀ X, reduces X A → reduces X ∅ ∨ reduces A X) ∧
      (¬ ∃ B, reduces A B ∧ ¬ reduces B A ∧
        ∀ X, reduces X B → ¬ reduces B X → reduces X A) ∧
      (∀ f : ℕ → ℕ, TuringReducible (fun n => Part.some (f n))
          (fun n => Part.some (if n ∈ A then 1 else 0)) →
        ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, f n ≤ g n) ∧
      (∀ B, reduces A B → ¬ reduces B A →
        ∃ C, reduces C B ∧ ¬ reduces B C ∧ isJoin A C B) ∧
      jumpOf A W ∧ jumpOf W D ∧ isJoin A V D

open Lean

def allowed (a : Name) : Bool :=
  #[`propext, `Classical.choice, `Quot.sound].contains a

def verify (base : Environment) : IO Unit := do
  if base.header.moduleNames.any ((`Yates).isPrefixOf ·) then
    throw <| IO.userError "The initial environment must not import Yates"
  let mut pending := [`Yates, `Yates.Further]
  let mut seen : NameSet := {}
  let mut batch : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  while !pending.isEmpty do
    let mod := pending.head!
    pending := pending.tail!
    if seen.contains mod then continue
    seen := seen.insert mod
    count := count + 1
    let (data, _) ← readModuleData (← findOLean mod)
    for dep in data.imports do
      if (`Yates).isPrefixOf dep.module then pending := dep.module :: pending
      else unless base.header.moduleNames.contains dep.module do
        throw <| IO.userError s!"Unexpected dependency {dep.module}"
    for c in data.constants do
      let n := c.name
      if c.isPartial then throw <| IO.userError s!"Partial declaration {n}"
      -- Do not add the compiler's runtime workers to the new environment.
      -- A proof referring to any such omitted declaration would fail replay.
      if c.isUnsafe then
        let .str _ s := n | throw <| IO.userError s!"Unexpected runtime name {n}"
        unless (c matches .defnInfo _ | .axiomInfo _) && (s.startsWith "_cstage" ||
            s.startsWith "_elambda_" || s.startsWith "_spec_") do
          throw <| IO.userError s!"Unexpected runtime declaration {n}"
        continue
      if c matches .axiomInfo _ | .quotInfo _ then
        throw <| IO.userError s!"New axiom or primitive {n}"
      if batch.contains n || base.contains n then
        throw <| IO.userError s!"Duplicate declaration {n}"
      batch := batch.insert n c
  IO.println s!"Collected {batch.size} declarations from {count} project modules"
  let checked ← base.replay batch
  let mut st : CollectAxioms.State := {}
  for (n, _) in batch.toList do
    unless checked.contains n do throw <| IO.userError s!"Replay missed {n}"
    st := (((CollectAxioms.collect n).run checked).run st).2
  for a in st.axioms do
    unless allowed a do throw <| IO.userError s!"Unexpected axiom {a}"
  IO.println s!"Axioms across the replayed declarations {st.axioms}"
  let some (.thmInfo t) := checked.find? `Yates.yates_sets
    | throw <| IO.userError "Missing theorem Yates.yates_sets"
  unless Kernel.isDefEqGuarded checked {} t.type (mkConst ``statement) do
    throw <| IO.userError "The set theorem does not match the independent statement"
  IO.println "Yates.yates_sets has the expected type."
  let some (.thmInfo w) := checked.find? `Yates.SetForm.extended_sets
    | throw <| IO.userError "Missing theorem Yates.SetForm.extended_sets"
  unless Kernel.isDefEqGuarded checked {} w.type (mkConst ``stronger) do
    throw <| IO.userError "Mismatch in the theorem with prescribed double jump"
  IO.println "Yates.SetForm.extended_sets has the expected type."
  IO.println "Kernel replay passed."

set_option maxHeartbeats 0 in
run_cmd verify (← getEnv)

end Audit
