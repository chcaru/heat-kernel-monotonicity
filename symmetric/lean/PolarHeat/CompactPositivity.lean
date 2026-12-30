/-
Analyticity, strict positivity and the midpoint convolution law from the classical kernel.
-/
import PolarHeat.IntrinsicJetRigidity
import PolarHeat.ClassicalPositivity
import PolarHeat.SymmetryLift
import PolarHeat.IntrinsicJoining
import PolarHeat.Semigroup

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t s : ℝ}
namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

theorem time_analytic (a b : X) :
    AnalyticOnNhd ℝ (fun t => K t a b) (Set.Ioi (0:ℝ)) := by
  let p : X → TestJet E X := fun y => ⟨0,fun _ => y,contMDiffAt_const,0,Fin.elim0⟩
  have hh := (k.compact_rigidity (fun _ : Unit => 1) (fun _ => p a) (fun _ => p b)).1
  simpa [p,TestJet.mixed,TestJet.read,iteratedFDeriv_zero_apply] using hh

theorem positive (ht : 0 < t) (a b : X) : 0 < K t a b := by
  haveI := k.volume.1
  haveI := k.support
  haveI := Joined.connected (A := X) (segments E)
  exact k.strict_positive k.balance k.time_analytic ht a b

theorem stationary (x : X) : Bridge.Semigroup μ K (fun _ => x) := by
  refine ⟨fun _ ht => k.positive ht,fun _ ht => k.row ht,fun _ ht => k.column ht,
    fun _ _ _ => differentiable_const _,?_,?_⟩
  · intro t ht
    simp
    exact continuous_const
  intro t ht a b
  have he := k.law (half_pos ht) (half_pos ht) a b
  rwa [add_halves] at he

end HeatKernel
end
end PolarHeat.Riemann
