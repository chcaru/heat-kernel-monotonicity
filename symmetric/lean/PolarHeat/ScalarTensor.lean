/-
Successive covariant derivatives of a smooth scalar field on arbitrary tangent arguments.
-/
import PolarHeat.FrameTransfer
import PolarHeat.RecenterPull
import PolarHeat.CovariantSlots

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

def tensor (f : X → ℝ) (p : X) (v : Fin n → TangentSpace 𝓘(ℝ,E) p) :=
  covariant (chartForm p) (inChart E f p) n (chartAt E p p,fun i => v i)

omit [IsRiemannianManifold 𝓘(ℝ,E) X] [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem scalar_chart (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (hz : z ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (inChart E f p) z := by
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E p).open_target.mem_nhds hz)
  exact contMDiffAt_iff_contDiffAt.mp ((hf _).comp z hs)

omit [IsRiemannianManifold 𝓘(ℝ,E) X] in
theorem scalar_reg (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (p : X) :
    ∀ᶠ z in 𝓝 (chartAt E p p), ContDiffAt ℝ ∞ (chartForm p) z ∧ Positive (chartForm p z) ∧
      ContDiffAt ℝ ∞ (inChart E f p) z := by
  filter_upwards [(chartAt E p).open_target.mem_nhds
    ((chartAt E p).map_source (mem_chart_source E p))] with z hz
  exact ⟨(chartForm_smooth p).contDiffAt ((chartAt E p).open_target.mem_nhds hz),
    positive_chart hz,scalar_chart hf hz⟩

end Levi
end
end PolarHeat.Riemann
