/-
Discharge the singular input on the coroot space with its intrinsic classical heat kernel.
-/
import PolarHeat.FullStratum
import PolarHeat.CorootImplication

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Stratum

theorem Restricted.stratum (hq : Λ = corootSpan Q) (a d : V) (e : Line Q a d) :
    Formula Q (fun t z => K t (q.expo 0) (q.expo (q.J.axis z))) a d :=
  Stratum.formula (q.star_flow s k hq) e

include q in
/-- All time quantifiers and the fixed geodesic on any Cartan presentation
with its coroot periods. -/
theorem Restricted.coroot (c : Cartan Q) (hq : Λ = corootSpan Q) :
    Equivalent K (c.Listed Λ) ∧ (¬c.Listed Λ → {t | Good K t}.Finite ∧ FixedRise K) :=
  q.of_formula s k c hq (q.stratum s k hq)
end
end PolarHeat.Riemann
