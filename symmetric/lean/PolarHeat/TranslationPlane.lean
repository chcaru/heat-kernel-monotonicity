/-
The transvection flows act as translations on any maximal flat.
-/
import PolarHeat.MovingPlane
import PolarHeat.GeometricPair
import PolarHeat.CommutingJacobi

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
    (hf : (R.pair h x).Flat F)

def plane : MovingPlane E (R.Exp h x) F.subtypeₗᵢ where
  flow v := R.drift h x v
  move := by
    intro u t y
    apply h.inj
    change b (h.move (flow (R.P h x u) t) (R.Exp h x y)) =
      b (R.Exp h x ((y : TangentSpace 𝓘(ℝ,E) x) + t • (u : TangentSpace 𝓘(ℝ,E) x)))
    rw [← h.apply,h.rep_move (h.member (R.P_mem h x u) t),R.Exp_image h,R.Exp_image h,
      add_comm,map_add,map_smul]
    have hc : Commute (R.P h x u) (R.P h x y) := hf.abelian _ u.2 _ y.2
    letI := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
    rw [NormedSpace.exp_add_of_commute (hc.smul_left t)]
    rfl
end Reflections

end
end PolarHeat.Riemann
