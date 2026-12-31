/-
A solution on the unit interval gives a classical solution near the center, including the time rescaling of velocity.
-/
import PolarHeat.SprayTimeChange

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

namespace IntervalChart

variable {U : E × E → C(I,E × E)} (H : GeodesicFamily g x U)

variable {f : ℝ → E × E} {a b : ℝ}

variable {h c t : ℝ}

open GeodesicFamily
omit [FiniteDimensional ℝ E]
theorem expand (hf : solves g f) (hh : 0 < h) (c : ℝ) :
    let u := fun t => slow (2*h)⁻¹ (f (pin c h t))
    ∀ᶠ t in 𝓝 c, HasDerivAt u (spray g (u t)) t := by
  filter_upwards [ball_mem_nhds c hh] with t ht
  obtain ⟨ha,hb⟩ := inside hh ht
  have hx := (hf _ (Set.Ioo_subset_Icc_self (inside hh ht))).hasDerivAt (Icc_mem_nhds ha hb)
  exact reparam (pin_deriv _ _ _) hx

theorem scale_length (hh : 0 < h) (u v : ℝ) :
    |win c h u - win c h v| = |u-v| * (2*h) := by
  rw [show win c h u - win c h v = (u-v)*(2*h) by unfold win; ring,abs_mul,
    abs_of_pos (by positivity : 0 < 2*h)]

theorem normal_length (hh : 0 < h) (s t : ℝ) :
    |pin c h s - pin c h t| = |s-t| / (2*h) := by
  rw [pin,pin,← sub_div,show s-c+h-(t-c+h) = s-t by ring,abs_div,
    abs_of_pos (by positivity : 0 < 2*h)]

end IntervalChart
end
end PolarHeat.Geometry
