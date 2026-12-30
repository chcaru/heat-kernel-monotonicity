/-
Smooth parameterized isometries with a uniform bound on displacement.
-/
import PolarHeat.IntrinsicSpectrum
import PolarHeat.ChartStretch
import PolarHeat.PolarCoordinates
import PolarHeat.MidpointScale

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace Reflections
variable (R : Reflections E X) (p : X)

def motion (z : E) : X ≃ᵢ X :=
  R.s ((chartAt E p).symm z) * R.s p

omit [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem stationary (x : X) : R.motion p (chartAt E p p) x = x := by
  rw [motion,IsometryEquiv.mul_apply,(chartAt E p).left_inv (mem_chart_source E p)]
  exact (R.point p).2.1 x

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]

open Representation

theorem double (x y z : X) : dist (R.s x z) (R.s y z) ≤ 2 * dist x y := by
  haveI : Nonempty X := ⟨x⟩
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := orthogonal_model E X
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  let M := R.pair h x
  obtain ⟨F,-,hf⟩ := M.flat_through 0
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  exact (R.radialMetric h x hf).double_dist x y z

theorem displacement : ∃ C > (0:ℝ), ∀ᶠ z in 𝓝 (chartAt E p p),
    ∀ x, dist (R.motion p z x) x ≤ C * dist z (chartAt E p p) := by
  obtain ⟨K,hK,h⟩ := stretch_chart (E := E) p
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [h] with z hz x
  have he := R.double ((chartAt E p).symm z) p (R.s p x)
  rw [(R.point p).2.1] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hz two_pos.le)

theorem motion_smooth (x : X) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun z => R.motion p z x) (chartAt E p p) :=
  (Reflection.fixed R (R.s p x) _).comp _ (contMDiffOn_chart_symm.contMDiffAt
    ((chartAt E p).open_target.mem_nhds ((chartAt E p).map_source (mem_chart_source E p))))
end Reflections

end
end PolarHeat.Riemann
