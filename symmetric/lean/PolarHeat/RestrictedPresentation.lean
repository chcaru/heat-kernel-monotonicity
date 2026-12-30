/-
Derive every geometric and analytic polar input for an arbitrary restricted presentation.
-/
import PolarHeat.PullSheetAnalysis
import PolarHeat.IntrinsicSheets
import PolarHeat.CanonicalRoots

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

include s in
set_option maxHeartbeats 800000 in
theorem Restricted.presentation :
    ∃ g : MetricRoots X Q Λ, g.T.pole = q.expo 0 ∧ g.T.chart = q.expo ∘ q.J.axis ∧
      Coordinates E g ∧ PolarAnalysis g ∧
      ∀ [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ},
        HeatKernel E μ K → SheetAnalysis g μ K := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨e,he⟩ := q.initial
  let x := q.expo 0
  let M := R.pair h x
  let F := (e.toLinearIsometry.comp q.J.axis).range
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  have hf : M.Flat F := R.intrinsic_flat h q e he
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  obtain ⟨r⟩ := R.roots_agree h q e he
  let c := R.periods_agree h q e he
  let d := R.metricRoots h x hf
  have a := R.frames_agree h q e he
  let g := d.pull c r a
  have hg : g.D.endpoint = q.expo := funext fun v => (R.agree h q e he v).symm
  have hx : g.T.chart = q.expo ∘ q.J.axis := by
    funext v
    rw [← g.D.flat,hg]
    rfl
  have hc : Coordinates E g := by
    refine ⟨g.central q.simple q.nonzero,?_,?_,?_,?_,?_⟩ <;> rw [hg]
    · exact q.smooth
    · exact q.initial
    · exact q.rays
    · exact q.periods
    exact q.jacobi
  have hs [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
      (k : HeatKernel E μ K) : SheetAnalysis g μ K :=
    (R.sheet_analysis h x hf s k).pull c r d a q.simple q.nonzero (R.regular_sheets h x hf s k)
  refine ⟨g,rfl,hx,hc,?_,fun k => hs k⟩
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,K,k⟩ := s.kernel.1
  exact ⟨inferInstance,inferInstance,μ,k.volume.1,K,s.resolved k,(hs k).polar⟩
end
end PolarHeat.Riemann
