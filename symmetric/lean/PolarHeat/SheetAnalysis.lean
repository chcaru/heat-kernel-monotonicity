/-
All heat data used to pass a polar covering to the period and slice tests.
-/
import PolarHeat.ClassicalSheets
import PolarHeat.RegularMidpoints

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

open Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}

/-- Midpoint estimates and regular expansions on one actual presentation.
The weight is determined by the kernel, even in dimension zero. -/
structure SheetAnalysis (g : MetricRoots X Q Λ) [MeasurableSpace X]
    (μ : Measure X) (K : ℝ → X → X → ℝ) : Prop where
  probability : IsProbabilityMeasure μ
  spectral : Nonempty (LaplaceData μ K)
  polar : PolarData Λ Q (onFlat g.T K)
  bridge : BridgeInput g.T μ K (diagWeight K g.T.pole)
  midpoint : SheetEstimates g.M μ K (diagWeight K g.T.pole) g.T.pole g.T.chart
  sheets : SheetExpansion Λ Q (diagWeight K g.T.pole) (translated K g.T.pole g.T.chart)

variable {g : MetricRoots X Q Λ} [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} {K : ℝ → X → X → ℝ}

theorem SheetAnalysis.assemble (p : IsProbabilityMeasure μ) (l : LaplaceData μ K)
    (h : PolarData Λ Q (onFlat g.T K))
    (b : BridgeInput g.T μ K (diagWeight K g.T.pole))
    (e : RegularSheets Λ Q (diagWeight K g.T.pole) g.T K) : SheetAnalysis g μ K := by
  haveI := p
  exact ⟨p,⟨l⟩,h,b,b.estimates l g.D e,
    l.sheets g.D ((b.bounds g.T.pole).size.mono fun _ ht => ht.2) e⟩

theorem SheetAnalysis.upstairs {Y : Type} [MetricSpace Y] {L : Submodule ℤ V}
    {P : LocalFlats Y L} {T : Transvection P} {p : X → Y}
    (h : SheetAnalysis g μ K) (c : PolarCover T g.T p) : Upstairs T Q Λ :=
  ⟨X,inferInstance,inferInstance,inferInstance,inferInstance,μ,h.probability,
    g.M,g.T,p,K,diagWeight K g.T.pole,c,h.spectral,g.rot,h.midpoint,h.sheets⟩
end
end PolarHeat.Riemann
