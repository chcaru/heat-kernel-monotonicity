/-
Intrinsic heat, spectral, midpoint and sheet data on one geometrically constructed maximal flat.
-/
import PolarHeat.IntrinsicBridge
import PolarHeat.SheetAnalysis
import PolarHeat.IntrinsicPolarAnalysis

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

open Geometry

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (s : Symmetric E X) (k : HeatKernel E μ K)
include s k

theorem sheet_analysis :
    SheetAnalysis (R.metricRoots h x hf) μ K := by
  obtain ⟨p⟩ := s.resolved k
  exact SheetAnalysis.assemble k.volume.1 p (R.polar_data h x hf s k)
    (R.bridge h x hf s k) (R.regular_sheets h x hf s k)

end Reflections
open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

/-- One polar presentation carrying the midpoint and sheet estimates for every classical kernel. -/
theorem Symmetric.sheets (s : Symmetric E X) (x : X) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (Q : J → Factor W) (Λ : Submodule ℤ W) (g : MetricRoots X Q Λ),
      g.T.pole = x ∧ Coordinates E g ∧ PolarAnalysis g ∧
        ∀ [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ},
          HeatKernel E μ K → SheetAnalysis g μ K := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨A⟩ := s.reflections
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  let M := A.pair h x
  obtain ⟨F,-,hf⟩ := M.flat_through 0
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  let D := A.restricted h x hf
  refine ⟨F,inferInstance,inferInstance,inferInstance,M.Root F,inferInstance,M.roots hf,
    M.periods hf,A.metricRoots h x hf,rfl,⟨A.central h x hf,D.smooth,D.initial,
    D.rays,D.periods,D.jacobi⟩,?_,?_⟩
  · letI := borel X
    haveI : BorelSpace X := ⟨rfl⟩
    obtain ⟨μ,K,k⟩ := s.kernel.1
    exact ⟨inferInstance,inferInstance,μ,k.volume.1,K,s.resolved k,A.polar_data h x hf s k⟩
  exact fun k => A.sheet_analysis h x hf s k
end
end PolarHeat.Riemann
