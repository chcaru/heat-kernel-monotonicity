/-
Equivalence of the commutation and metric tests for each tangent pair.
-/
import PolarHeat.CommuteFromLength
import PolarHeat.MaximalAbelian
import PolarHeat.IntrinsicJacobi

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

open Geometry Metric
variable [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]

theorem commute_iff (w : TangentSpace 𝓘(ℝ,E) x) :
    Commute ((R.pair h x).P v) ((R.pair h x).P w) ↔
      ∀ t : ℝ, ‖mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E)
        (R.Exp h x) (t • v) w‖^2 = ‖w‖^2 := by
  let M := R.pair h x
  constructor
  · intro hc t
    have hv : Commute (M.P (t • v)) (M.P w) := by rw [map_smul];exact hc.smul_left _
    have hw := R.transport h x _ w w (M.d_commuting hv)
    have hh := Change.differential E E (R.shift h x (t • v)) x w w
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
    rw [hw]
    exact hh
  intro he
  obtain ⟨F,hv,hf⟩ := M.flat_through v
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  apply M.commute_of_length hf (⟨v,hv⟩ : F) w
  intro t
  rw [← R.jacobi h x hf]
  exact he t
end Reflections

end
end PolarHeat.Riemann
