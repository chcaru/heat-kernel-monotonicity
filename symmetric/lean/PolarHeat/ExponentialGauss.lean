/-
Gauss lemma on the entire tangent space of a globally symmetric manifold, singular vectors included.
-/
import PolarHeat.InducedMetric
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

open Geometry Submodule

theorem induced_origin :
    induced E (R.Exp h x) 0 = innerSL ℝ := by
  ext u w
  change ⟪mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) 0 u,
    mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) 0 w⟫ = ⟪u,w⟫
  rw [R.initial h x u,R.initial h x w,R.Exp_zero h]

theorem gauss :
    induced E (R.Exp h x) v v = innerSL ℝ v := by
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  let M := R.pair h x
  obtain ⟨F,hv,hf⟩ := M.flat_through v
  let a : F := ⟨v,hv⟩
  haveI : Finite (M.Root F) := M.root_finite hf
  letI := Fintype.ofFinite (M.Root F)
  ext w
  change ⟪mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) v v,
    mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) v w⟫ = ⟪v,w⟫
  rw [R.transport h x v v v (M.d_commuting (Commute.refl _)),
    R.transport h x v w _ (M.d_point hf a w)]
  refine (Change.differential E E (R.shift h x v) x v (M.jacobi hf a w)).trans ?_
  have he := M.flat_component hf a w
  calc
    _ = ⟪F.starProjection v,M.jacobi hf a w⟫ := by rw [starProjection_eq_self_iff.mpr hv]
    _ = _ := by
      rw [F.inner_starProjection_left_eq_right,he,← F.inner_starProjection_left_eq_right,
        starProjection_eq_self_iff.mpr hv]
end Reflections

end
end PolarHeat.Riemann
