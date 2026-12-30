/-
Use a tangent orthonormal frame to define the Hilbert norm of the iterated derivative.
-/
import PolarHeat.ChartLaplacian
import PolarHeat.CovariantPull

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

open Change Geometry.Tensor

attribute [local instance] tangentFinite

variable (E) in
def covariantNorm (f : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  Real.sqrt (∑ i : Fin n → Fin (Module.finrank ℝ E),
    (covariant (chartForm x) (inChart E f x) n
      (chartAt E x x,fun j => frame E x (i j)))^2)

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma frame_unit (x : X) (i : Fin (Module.finrank ℝ E)) :
    chartForm x (chartAt E x x) (frame E x i) (frame E x i) = 1 := by
  simp only [frame,chart_differential,chartForm_eq,metric,inverse_chart_differential]
  rw [(chartAt E x).left_inv (mem_chart_source E _)]
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ,E) x)
  exact (real_inner_self_eq_norm_sq (b i)).trans
    ((congrArg (fun r : ℝ => r^2) (b.orthonormal.1 i)).trans (one_pow 2))
end
end PolarHeat.Riemann
