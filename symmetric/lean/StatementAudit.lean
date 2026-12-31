/-
Audit the expressions that state the reader theorems. Follow types,
definitions and all inductive constructors, including implicit arguments.
Proof terms are checked separately by Audit.lean and the kernel replays.
-/
import ClassificationStatement
import Lean.Elab.Command

open Lean

namespace StatementAudit

def owned (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[i.toNat]!
  guard ((`PolarHeat).isPrefixOf m || m == `ClassificationStatement)
  pure m

def walk (env : Environment) (n : Name) : Elab.Command.CommandElabM NameSet := do
  let some (.thmInfo root) := env.checked.get.find? n | throwError "expected a theorem at {n}"
  let mut stack := root.type.getUsedConstants
  let mut seen : NameSet := {}
  while !stack.isEmpty do
    let k := stack.back!
    stack := stack.pop
    if seen.contains k then continue
    let some m := owned env k | continue
    let some c := env.checked.get.find? k | throwError "unknown declaration {k}"
    seen := seen.insert k
    stack := stack ++ c.type.getUsedConstants
    let mut kind := ""
    match c with
    | .axiomInfo _ => throwError "unexpected project postulate {k}"
    | .defnInfo d =>
      stack := stack ++ d.value.getUsedConstants
      kind := "definition"
    | .inductInfo d =>
      stack := stack ++ d.ctors.toArray
      kind := "inductive"
    | .opaqueInfo d =>
      stack := stack ++ d.value.getUsedConstants
      kind := "opaque"
    | .ctorInfo _ => kind := "constructor"
    | .thmInfo _ => kind := "lemma"
    | .recInfo _ => kind := "recursor"
    | .quotInfo _ => throwError "unexpected quotient constant {k}"
    IO.println s!"term\t{n}\t{kind}\t{m}\t{k}"
  IO.println s!"checked\t{n}\t{seen.toList.length}"
  return seen

end StatementAudit

/- Check old conditional statements as positive controls. The intermediate
unconditional readers quantify over the geometric table in their conclusion.
The outer readers do not even refer to that presentation. -/
run_cmd do
  let env ← getEnv
  let common := [``PolarHeat.MetricRoots, ``PolarHeat.BlockInputs, ``PolarHeat.CoverInputs,
    ``PolarHeat.RegularAnalysis]
  let full := [``PolarHeat.SymmetricInputs, ``PolarHeat.SliceInputs] ++ common
  let old := ``PolarHeat.Background :: full
  let table := [``PolarHeat.Cartan, ``PolarHeat.Riemann.Restricted]
  for (n, required, forbidden) in [
      (``ClassificationStatement.from_roots, [], table ++ old),
      (``ClassificationStatement.from_lattice, [], table ++ old),
      (``ClassificationStatement.general, table, old),
      (``ClassificationStatement.excluded, table, old),
      (``ClassificationStatement.general_conditional, full, []),
      (``ClassificationStatement.excluded_conditional, common, [])] do
    let seen ← StatementAudit.walk env n
    for k in required do
      unless seen.contains k do throwError "{n} no longer detects control {k}"
    for k in forbidden do
      if seen.contains k then throwError "{n} mentions {k} in its statement closure"
