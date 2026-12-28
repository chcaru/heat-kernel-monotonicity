/-
Export all logical declarations in the selected library, with
dependencies followed by lean4export. See verify/check_classical.py.
-/
import Export

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root :: required := args.map String.toName
    | throw <| IO.userError "missing root module"
  let env ← importModules #[{module := root}] {}
  let mut aux := #[]
  let mut names := #[]
  let mut moduleCount := 0
  let mut proofCount := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    let project := root.isPrefixOf m
    if project then
      moduleCount := moduleCount + 1
      proofCount := proofCount + data.constants.size
      for c in data.constants do
        if c.isUnsafe then
          throw <| IO.userError s!"unexpected unsafe project declaration {c.name}"
        if c.isPartial then
          -- Lean's equation compiler emits operational companions for
          -- recursive definitions. Require the logical definition in every
          -- case and fail if anything exported actually uses the companion.
          unless c.name.getString! == "_unsafe_rec" do
            throw <| IO.userError s!"unexpected partial definition {c.name}"
          aux := aux.push c.name
          continue
        if let .axiomInfo _ := c then
          throw <| IO.userError s!"unexpected project axiom {c.name}"
        names := names.push c.name
  unless proofCount > 0 do
    throw <| IO.userError "incomplete module selection"
  IO.eprintln s!"Selected {moduleCount} project modules, {proofCount} declarations"
  -- An audited statement can be a corollary in an imported library,
  -- e.g. SmallRanks.main. Include it even if no new proof calls it.
  let mut extra := 0
  for c in required do
    unless names.contains c do
      match env.find? c with
      | some (.thmInfo _) => names := names.push c
      | _ => throw <| IO.userError s!"expected imported theorem {c}"
      extra := extra + 1
  IO.eprintln s!"Added {extra} imported theorem roots"
  IO.eprintln s!"Exporting {names.size} safe declarations, excluding {aux.size} runtime companions"
  M.run env do
    initState env
    dumpMetadata
    for c in names do
      modify fun st => { st with noMDataExprs := {} }
      dumpConstant c
    let seen := (← get).visitedConstants
    for c in names do
      unless seen.contains c do
        throw <| IO.userError s!"missing export root {c}"
    for c in aux do
      unless seen.contains c.getPrefix && !seen.contains c do
        throw <| IO.userError s!"unexpected logical dependency for {c}"
    IO.eprintln s!"Exported {seen.size} constants including dependencies"
