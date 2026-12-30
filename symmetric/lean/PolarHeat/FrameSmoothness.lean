/-
Finite-dimensional families of linear functionals are smooth at a point if every evaluation is.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import PolarHeat.ModeSpace

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

open Module
variable [FiniteDimensional ℝ E]

-- Local variant of Mathlib's contDiffOn_clm_apply via its finite coordinate equivalence.
theorem smooth_by_values {G : E → E →L[ℝ] ℝ} {z : E} {n : ℕ∞ω}
    (h : ∀ v : E, ContDiffAt ℝ n (fun y => G y v) z) :
    ContDiffAt ℝ n G z := by
  let d := finrank ℝ E
  have hd : d = finrank ℝ (Fin d → ℝ) := (finrank_fin_fun ℝ).symm
  let a := ContinuousLinearEquiv.ofFinrankEq hd
  let e := (a.arrowCongr (1 : ℝ ≃L[ℝ] ℝ)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp G,← e.symm_comp_self]
  exact e.symm.contDiff.contDiffAt.comp z (contDiffAt_pi.mpr fun i => h _)

end
end PolarHeat.Riemann.Modes
