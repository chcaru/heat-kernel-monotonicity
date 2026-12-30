/-
Metric rows along every maximal flat in the actual exponential chart.
-/
import PolarHeat.JacobiMetric
import PolarHeat.IntrinsicJacobi
import PolarHeat.InducedMetric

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

open Real

theorem metric_inner (a : F) (w z : TangentSpace 𝓘(ℝ,E) x) :
    induced E (R.Exp h x) a w z =
      ⟪(R.pair h x).jacobi hf a w,(R.pair h x).jacobi hf a z⟫ := by
  let T := TangentSpace 𝓘(ℝ,E) x
  let M := R.pair h x
  change ⟪mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) (R.Exp h x) a w,
    mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) (R.Exp h x) a z⟫ = _
  have hw := R.transport h x a w (M.jacobi hf a w) (M.d_point hf a w)
  have hz := R.transport h x a z (M.jacobi hf a z) (M.d_point hf a z)
  rw [hw,hz]
  exact Change.differential E E (R.shift h x a) x _ _

include hf in
theorem flat_row (a : F) (hv : v ∈ F) :
    induced E (R.Exp h x) a v = innerSL ℝ v := by
  ext z
  rw [R.metric_inner h x hf,(R.pair h x).flat_inner hf a hv]
  rfl

theorem root_row (a : F) (i : (R.pair h x).Root F) (hv : v ∈ (R.pair h x).joint i.1) :
    induced E (R.Exp h x) a v = sinc (π*⟪((R.pair h x).roots hf i).a,a⟫)^2 • innerSL ℝ v := by
  ext z
  rw [R.metric_inner h x hf,(R.pair h x).root_inner hf i a hv]
  rfl
end Reflections

end
end PolarHeat.Riemann
