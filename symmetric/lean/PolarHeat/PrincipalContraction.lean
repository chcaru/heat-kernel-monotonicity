/-
The principal trace term for every sufficiently small fixed contraction.
-/
import PolarHeat.ContractedTrace
import PolarHeat.FaceMixedDerivative

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Metric
variable [MeasurableSpace V] [BorelSpace V]

variable {ε : ℝ}
attribute [local instance] formNorm formSpace
namespace LocalData
variable (m : LocalData R G q d) (j : InteriorAt R ((1-ε) • q) G)

theorem trace_principal (he : 0 < ε) (hl : ε < 1)
    (hk : m.a.h =ᶠ[𝓝 ((-ε) • q)] fun z => exp (logWall R q z)) :
    trace2 R q (m.principal j) =ᶠ[𝓝 0] fun s =>
      2 * μ0 R q * traceBF R q ((1-ε) • (q+s • d)) := by
  filter_upwards [trace2_local R q (m.BF_principal j he hl hk)] with s hs
  rw [hs,trace2,moved_hessian,covariance_trace m.flow,traceBF]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
theorem principal_positive (R : ι → Factor V) (q d : V) (he : 0 < ε) (hl : ε < 1) :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 < BF R q ((1-ε) • (q+s • d)) := by
  have ht := (translated q d).const_smul (1-ε)
  filter_upwards [ht.eventually (BF_near R q he hl)] with s hs
  rw [hs]
  exact mul_pos (exp_pos _) (exp_pos _)

end LocalData

end
end PolarHeat.Stratum
