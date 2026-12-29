/-
Audit every project declaration in the named modules and their
submodules. Walk the kernel expressions of definitions and proofs
directly, including private and generated declarations. This code
is compiled separately from both libraries under review.
-/
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean

def auditProject (prefixes : List Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut modules := 0
  let mut theorems := 0
  let mut todo := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if prefixes.any (fun p => p.isPrefixOf mod) then
      modules := modules + 1
      IO.println s!"imported {mod}"
      for c in data.constants do
        if c matches .thmInfo _ then theorems := theorems + 1
        todo := todo.push c.name
  let roots := todo.size
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some c := env.checked.get.find? name
      | throwError "unknown kernel constant {name}"
    todo := todo ++ c.type.getUsedConstants
    match c with
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains name do
        throwError "unexpected axiom {name}"
      axioms := axioms.insert name
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | .recInfo _ | .ctorInfo _ | .quotInfo _ => pure ()
  unless axioms.toList.length == 3 && modules > 0 && theorems > 0 do
    throwError "empty or incomplete import audit"
  IO.println s!"{modules} modules, {roots} declarations, {theorems} theorem entries"
  IO.println s!"{seen.toList.length} reachable constants, only propext, Classical.choice, Quot.sound"
