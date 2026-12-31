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
The outer readers avoid it. The general heat tests and the Grassmannian
calculation also avoid any assumptions on point symmetries. -/
run_cmd do
  let env ← getEnv
  let common := [``PolarHeat.MetricRoots, ``PolarHeat.BlockInputs, ``PolarHeat.CoverInputs,
    ``PolarHeat.RegularAnalysis]
  let full := [``PolarHeat.SymmetricInputs, ``PolarHeat.SliceInputs] ++ common
  let old := ``PolarHeat.Background :: full
  let table := [``PolarHeat.Cartan, ``PolarHeat.Riemann.Restricted]
  let excluded := [``PolarHeat.Riemann.Symmetric] ++ table ++ old
  let bare := ``PolarHeat.Riemann.TensorIsometry.Symmetries :: excluded
  let point := [``PolarHeat.Riemann.Levi.PointHeat, ``PolarHeat.Riemann.ProbabilityVolume]
  let raw := [``PolarHeat.Riemann.Levi.PointHeat, ``PolarHeat.Riemann.Volume.Raw]
  let tensor := ``PolarHeat.Riemann.Levi.tensor :: point
  let cover := [``PolarHeat.Riemann.RiemannianCover, ``PolarHeat.Riemann.Sheets.count] ++ raw ++ point
  let jets := ``PolarHeat.Riemann.TestJet :: point
  let kernel := ``PolarHeat.Riemann.HeatKernel :: point
  let roots := [``PolarHeat.Riemann.TensorIsometry.Symmetries,
    ``PolarHeat.Riemann.CurvatureData, ``PolarHeat.Riemann.correction] ++ point
  let frames := [``PolarHeat.ThreePlane.Framed]
  for (n, required, forbidden) in [
      (``ClassificationStatement.from_roots,
        ``PolarHeat.Riemann.ProductMetric.RootList :: point, excluded),
      (``ClassificationStatement.from_volume,
        ``PolarHeat.Riemann.ProductMetric.RootList :: raw,
        ``PolarHeat.Riemann.ProbabilityVolume :: excluded),
      (``ClassificationStatement.from_lattice, [``PolarHeat.FlatBlocks.StandardSum], excluded),
      (``ClassificationStatement.from_face, ``PolarHeat.Riemann.offError :: roots, excluded),
      (``ClassificationStatement.from_cancellation, roots, excluded),
      (``ClassificationStatement.oriented_unit, frames, bare),
      (``ClassificationStatement.oriented_limit, frames ++ point, bare),
      (``ClassificationStatement.compact_kernel, kernel, bare),
      (``ClassificationStatement.compact_tests, jets, bare),
      (``ClassificationStatement.component_kernel, kernel, bare),
      (``ClassificationStatement.component_tests, jets, bare),
      (``ClassificationStatement.bad_time,
        [``PolarHeat.Riemann.Levi.PointHeat, ``PolarHeat.Riemann.Affine.Good,
          ``PolarHeat.Riemann.Affine.Minimizing], bare),
      (``ClassificationStatement.ordinary_kernel, raw ++ point, bare),
      (``ClassificationStatement.component_log, point, bare),
      (``ClassificationStatement.component_growth, tensor, bare),
      (``ClassificationStatement.component_distant, tensor, bare),
      (``ClassificationStatement.component_cover, cover, bare),
      (``ClassificationStatement.general, table, old),
      (``ClassificationStatement.excluded, table, old),
      (``ClassificationStatement.general_conditional, full, []),
      (``ClassificationStatement.excluded_conditional, common, [])] do
    let seen ← StatementAudit.walk env n
    for k in required do
      unless seen.contains k do throwError "{n} no longer detects control {k}"
    for k in forbidden do
      if seen.contains k then throwError "{n} mentions {k} in its statement closure"

/- Record references in the actual proof and definition bodies once per
declaration. The verifier can then follow any of the 196 reader proofs,
including paths that cross helper definitions or private declarations.
Do not add edges for the declaration's type. -/
run_cmd do
  let env ← getEnv
  let mut localNames : NameSet := {}
  let mut repeated := 0
  let mut thms := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PolarHeat).isPrefixOf mod || mod == `ClassificationStatement then
      for c in data.constants do
        if let .thmInfo a := c then
          thms := thms + 1
          let some (.thmInfo b) := env.checked.get.find? c.name
            | throwError "theorem missing from environment {c.name}"
          unless a.type == b.type && a.value == b.value do
            throwError "conflicting theorem entry {c.name} in {mod}"
        if localNames.contains c.name then
          unless c matches .thmInfo _ do throwError "duplicate non-theorem {c.name}"
          repeated := repeated + 1
        localNames := localNames.insert c.name
  IO.println s!"theorem entries\t{thms}\trepeated\t{repeated}"
  for n in localNames.toList do
    let some c := env.checked.get.find? n | throwError "unknown kernel constant {n}"
    let some body := (match c with
      | .thmInfo d => some d.value
      | .defnInfo d => some d.value
      | .opaqueInfo d => some d.value
      | _ => none) | continue
    let refs := body.getUsedConstants.filter (fun k => localNames.contains k)
    let tag := if c matches .thmInfo _ then "proof" else "value"
    IO.println (String.intercalate "\t" (["uses", tag, n.toString] ++ refs.toList.map toString))
