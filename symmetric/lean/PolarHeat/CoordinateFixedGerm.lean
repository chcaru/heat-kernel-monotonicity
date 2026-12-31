/-
Fixed germs of pointed isometries in a single chart.
-/
import PolarHeat.IsometryCoordinates

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace IsolatedSymmetry

open Change
variable (E : Type) [TopologicalSpace E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    {p : X} {s : X ≃ᵢ X}

lemma chart_square (h : s p = p) (hi : Function.Involutive s) :
    ∀ᶠ y in 𝓝 (chartAt E p p), coord E E s p (coord E E s p y) = y := by
  let U := chartAt E p
  have ht := Change.lift E E s p
  rw [h] at ht
  filter_upwards [ht,U.open_target.mem_nhds (U.map_source (mem_chart_source _ _))] with y hy hz
  change chartAt E (s p) (s ((chartAt E p).symm (coord E E s p y))) = y
  rw [h,hy,hi]
  exact U.right_inv hz

lemma chart_fixed (h : s p = p) :
    (∀ᶠ x in 𝓝 p, s x = x → x = p) ↔
    ∀ᶠ y in 𝓝 (chartAt E p p), coord E E s p y = y → y = chartAt E p p := by
  let U := chartAt E p
  have hu : p ∈ U.source := mem_chart_source _ _
  have hh := Change.lift E E s p
  rw [h] at hh
  have ht := (U.symm.continuousAt (U.map_source hu)).tendsto
  rw [U.left_inv hu] at ht
  constructor
  · intro hx
    filter_upwards [ht.eventually hx,hh,U.open_target.mem_nhds (U.map_source hu)] with y hy he hz hf
    rw [hf] at he
    exact (U.right_inv hz).symm.trans (congrArg U (hy he.symm))
  intro he
  filter_upwards [(U.continuousAt hu).eventually he,U.open_source.mem_nhds hu] with x hx hm hs
  apply U.injOn hm hu
  apply hx
  change chartAt E (s p) (s (U.symm (U x))) = U x
  rw [U.left_inv hm,hs,h]

end IsolatedSymmetry

end
end PolarHeat.Riemann
