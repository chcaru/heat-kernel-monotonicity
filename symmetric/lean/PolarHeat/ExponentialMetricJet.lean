/-
Derive the second-order metric jet of the true exponential in all tangent directions, including singular ones.
-/
import PolarHeat.RadialNormalMetric
import PolarHeat.ExponentialGauss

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

open Geometry NormalCurvature

theorem radial_second : NormalCurvature.Radial (R.pair h x) (induced E (R.Exp h x)) := by
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  refine ⟨induced_smooth (R.Exp_smooth h x),R.induced_origin h x,?_,?_⟩
  · intro y v w
    change ⟪mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) y v,
      mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) y w⟫ = _
    rw [real_inner_comm]
    rfl
  intro z w
  let M := R.pair h x
  obtain ⟨F,hz,hf⟩ := M.flat_through z
  let a : F := ⟨z,hz⟩
  haveI : Finite (M.Root F) := M.root_finite hf
  letI := Fintype.ofFinite (M.Root F)
  have he : (fun t : ℝ => induced E (R.Exp h x) (t • z) w w) =
      fun t : ℝ => (M.frame hf).form (t • a) w := by
    funext t
    change ⟪mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) (t • z) w,
      mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) (t • z) w⟫ = _
    rw [real_inner_self_eq_norm_sq]
    exact R.jacobi h x hf (t • a) w
  rw [he]
  exact frame_jet M hf a w

end Reflections
end
end PolarHeat.Riemann
