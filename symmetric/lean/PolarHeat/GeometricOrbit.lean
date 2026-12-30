/-
The Riemannian manifold realizes the symmetric matrix orbit; shortest tangents are obtained from metric segments.
-/
import PolarHeat.GeometricPair
import PolarHeat.SymmetricOrbit
import PolarHeat.SegmentExponential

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

def orbit : (R.pair h x).Orbit X where
  b := b
  continuous := h.smooth.continuous
  inj := h.inj
  o := x
  center := rfl
  move := h.move
  action := h.move_apply
  exp := R.Exp h x
  image := R.Exp_image h x
  shortest := R.shortest h x
  joined := R.joined
  sym := R.metric
  short := by
    obtain ⟨r,hr,h₁,h₂,-⟩ := R.around h x
    exact ⟨r,hr,h₁,h₂⟩

end Reflections

end
end PolarHeat.Riemann
