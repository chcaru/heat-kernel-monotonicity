/-
A smooth local section of the exponential at the pole.
-/
import PolarHeat.ExponentialGauss
import PolarHeat.ParameterInverse
import PolarHeat.ExponentialChart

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

variable (x : X)
open Geometry Parameters

theorem pole_logarithm : ∃ l : X → TangentSpace 𝓘(ℝ,E) x,
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) ∞ l x ∧
      ∀ᶠ y in 𝓝 x, R.Exp h x (l y) = y := by
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  have hp : Positive (induced E (R.Exp h x) 0) := by
    rw [R.induced_origin h]
    exact ⟨fun u v => real_inner_comm v u,fun _ hv => real_inner_self_pos.mpr hv⟩
  have hi := regular_of_positive (R.Exp_smooth h x) rfl hp
  obtain ⟨ψ,hψ⟩ := hi.local_inverse (R.Exp_smooth h x)
  refine ⟨ψ ∘ chartAt E x,?_,?_⟩
  · have hc := hψ.regular.self_of_nhds
    change ContDiffAt ℝ ∞ ψ (chartAt E (R.Exp h x 0) (R.Exp h x 0)) at hc
    rw [R.Exp_zero h] at hc
    exact (contMDiffAt_iff_contDiffAt.mpr hc).comp x
      (contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds (mem_chart_source E x)))
  rw [← R.Exp_open h x,Filter.eventually_map]
  filter_upwards [hψ.left] with v hv
  change ψ (chartAt E (R.Exp h x 0) (R.Exp h x v)) = v at hv
  rw [R.Exp_zero h] at hv
  rw [Function.comp_apply,hv]

end Reflections
end
end PolarHeat.Riemann
