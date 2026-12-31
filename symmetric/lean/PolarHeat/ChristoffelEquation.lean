/-
The affine geodesic equation in a chart, using the Christoffel map obtained by polarizing the metric derivative.
-/
import PolarHeat.MetricSprayGerm
import PolarHeat.ChristoffelMap

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

namespace Affine
variable {γ : ℝ → X} {c : ℝ}

def equation (g : E → Form E) (z : ℝ → E) (c : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 c, HasDerivAt z (deriv z t) t ∧ HasDerivAt (deriv z)
    (-Geometry.Tensor.symbols g (z t) (deriv z t) (deriv z t)) t

theorem trajectory {g : E → Form E} {z : ℝ → E} :
    equation g z c ↔ ∃ f : ℝ → E × E, ∀ᶠ t in 𝓝 c,
      z t = (f t).1 ∧ HasDerivAt f (spray g (f t)) t := by
  constructor
  · intro h
    refine ⟨fun t => (z t,deriv z t),?_⟩
    filter_upwards [h] with t ht
    rw [Geometry.Tensor.diagonal,neg_neg] at ht
    exact ⟨rfl,ht.1.prodMk ht.2⟩
  rintro ⟨f,h⟩
  have hd : ∀ᶠ t in 𝓝 c, HasDerivAt z (f t).2 t := by
    filter_upwards [h,h.eventually_nhds] with t ht hu
    exact (((ContinuousLinearMap.fst ℝ E E).hasFDerivAt).comp_hasDerivAt t ht.2).congr_of_eventuallyEq
      (hu.mono fun _ hw => hw.1)
  have he : deriv z =ᶠ[𝓝 c] fun t => (f t).2 := hd.mono (fun _ ht => ht.deriv)
  filter_upwards [h,hd,he.eventuallyEq_nhds] with t ht hu hv
  rw [Geometry.Tensor.diagonal,neg_neg,hu.deriv,ht.1]
  exact ⟨hu,(((ContinuousLinearMap.snd ℝ E E).hasFDerivAt).comp_hasDerivAt t ht.2).congr_of_eventuallyEq hv⟩

end Affine

end
end PolarHeat.Riemann
