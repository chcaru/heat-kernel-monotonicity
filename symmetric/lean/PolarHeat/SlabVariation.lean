/-
The uniform slab derivative gives the continuous pole derivative of the forcing at each positive time.
-/
import PolarHeat.PoleTrialBound
import PolarHeat.PackedFirstDerivative
import PolarHeat.HeatResponse

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
variable {v : E}
open Pole
include b

variable [CompactSpace X]

theorem slab_variation (hn : 2 * ((1:ℕ):ℝ) < -halfDim E + n) (ha : a ∈ S) (v : E)
    (s : ℝ) (hs : s ∈ Set.Ioo 0 t) (y : X) :
    Response.read (fderiv ℝ (Vary.pack (slab G F r χ n t)) a v) s y =
      variation (force G F r χ n) a v s y := by
  rw [Response.inside _ hs,Vary.derivative_value b.domain
    (fun _ h z => b.slab_regular hn h z) ha]
  simp only [variation,slab,if_pos hs.1]

theorem variation_continuous (hn : 2 * ((1:ℕ):ℝ) < -halfDim E + n)
    (ha : a ∈ S) (v : E) (s : ℝ) (hs : 0 < s) :
    Continuous (variation (force G F r χ n) a v s) := by
  have hi : s ∈ Set.Ioo 0 (s+1) := ⟨hs,lt_add_one _⟩
  have he : variation (force G F r χ n) a v s = fun y =>
      (fderiv ℝ (Vary.pack (slab G F r χ n (s+1))) a v)
        (⟨s,Set.Ioo_subset_Icc_self hi⟩,y) := by
    funext y
    rw [← b.slab_variation hn ha v s hi y,Response.inside _ hi]
  rw [he]
  exact Continuous.comp (ContinuousMap.continuous _) (continuous_const.prodMk continuous_id)
end Patch
end Moving
end
end PolarHeat.Riemann
