/-
A section of class C^(k+1) yields coefficients of class C^k.
-/
import PolarHeat.ConnectionComponents
import PolarHeat.SmoothSectionChart
import PolarHeat.ConnectionGerm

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

variable {C : Connection E X} {U : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable {k : ℕ∞ω}

theorem succ_le (hk : k ≤ ∞) : k + 1 ≤ ∞ := by simpa using add_le_add_left hk 1

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 150000 in
omit [IsRiemannianManifold 𝓘(ℝ,E) X] in
theorem regular_components (hk : k ≤ ∞) (hy : SectionAt (k+1) Y p) :
    ContDiffAt ℝ k (components p Y) (chartAt E p p) := by
  have ha := section_chart (succ_le hk) hy
  have hb := (coefficients_smooth (regular_form (E:=E) p)).of_le hk
  let F : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E →L[ℝ] E) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E E).toLinearIsometry.toContinuousLinearMap
  have hd : ContDiff ℝ k F := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=E →L[ℝ] E →L[ℝ] E)
    (F:=E →L[ℝ] E →L[ℝ] E) F
  have hc := hd.contDiffAt.comp
    (chartAt E p p) hb
  exact (ha.fderiv_right le_rfl).add (hc.clm_apply (ha.of_le (by exact le_self_add)))

end Levi
end
end PolarHeat.Riemann
