/-
Differentiate the scalar evaluation of a covariant tensor on tangent fields.
-/
import PolarHeat.TensorEvaluation
import PolarHeat.ScalarSectionDescent
import PolarHeat.TupleEvaluation

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

open Geometry Tensor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]

open Change

variable {f : X → ℝ} {n : ℕ}
    {V : Fin n → (x : X) → TangentSpace 𝓘(ℝ,E) x}

open Function

set_option maxHeartbeats 560000 in
theorem tensor_derivative (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (hv : ∀ i, FieldAt (V i) p) :
    let T := fun y => tensor f y (fun i => V i y)
    MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) T p ∧
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) T p =
      fderiv ℝ (fun z => covariant (chartForm p) (inChart E f p) n
        (z,fun i => coord p (V i) z)) (chartAt E p p) := by
  let T := fun y => tensor f y (fun i => V i y)
  let a := chartAt E p p
  let W := fun z => (z,fun i => coord p (V i) z)
  let B := covariant (chartForm p) (inChart E f p) n
  have he : inChart E T p =ᶠ[𝓝 a] B ∘ W := by
    filter_upwards [(chartAt E p).open_target.mem_nhds
      ((chartAt E p).map_source (mem_chart_source E p))] with z hz using tensor_chart hf hz V
  obtain ⟨hg,hp,hu⟩ := (scalar_reg hf p).self_of_nhds
  have hd := (smooth_covariant (W a) hg hp hu).differentiableAt (by simp)
  have hh := hasFDerivAt_pi.mpr fun i => (diff (hv i)).hasFDerivAt
  have hm := (hasFDerivAt_id a (𝕜:=ℝ)).prodMk hh
  obtain ⟨ha,hb⟩ := der_chart ((hd.comp a hm.differentiableAt).congr_of_eventuallyEq he)
  exact ⟨ha,hb.symm.trans he.fderiv_eq⟩

end Levi
end
end PolarHeat.Riemann
