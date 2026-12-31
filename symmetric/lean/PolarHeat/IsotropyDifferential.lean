/-
The linear isotropy representation is the differential of the corresponding isometry at the pole.
-/
import PolarHeat.EmbeddedOrbitVelocity
import PolarHeat.GeometricOrbit
import PolarHeat.RootPlane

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

theorem fixes_point (hu : A ∈ (R.pair h x).K) : h.move A x = x := by
  apply h.inj
  rw [h.move_apply hu.1]
  exact hu.2

theorem isotropy_differential (hu : A ∈ (R.pair h x).K)
    (v : TangentSpace 𝓘(ℝ,E) x) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (h.move A) x v = (R.pair h x).action A v := by
  let M := R.pair h x
  have he : A (M.P v M.o) = M.P (M.action A v) M.o := by
    rw [M.P_action hu,mul_apply_eq_comp,(M.K_inv hu).2]
    rfl
  change A (R.P h x v (b x)) = R.P h x _ (b x) at he
  rw [R.P_action h,R.P_action h] at he
  have ha := h.D_equivariant (isometry_smooth (h.move A)) x v
  rw [h.rep_move hu.1,R.fixes_point h hu] at ha
  exact h.D_inj x (ha.symm.trans he)

end Reflections

end
end PolarHeat.Riemann
