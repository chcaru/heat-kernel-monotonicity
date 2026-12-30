/-
The amplitude and its first time correction determine the tangential logarithmic derivative.
-/
import PolarHeat.NormalSlopeIdentity
import PolarHeat.FaceCoefficientUnique
import PolarHeat.FullStratum

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
variable {c : ℝ}

variable [FiniteDimensional ℝ V] (h : StarFlow R G) (e : Line R q d)
include h e

theorem first_log_rate (ho : ⟪q,d⟫ = 0) (hc : 0 < c)
    (ha : Expansion (fun t s => scaledFace R G q d t s / (c * amp R (q+s • d))) (fun _ => 1) b) :
    Tendsto (fun t => (fderiv ℝ (G t) q d / G t q - ampSlope R q d) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (deriv b 0)) := by
  have hd := ha.at_zero.self_of_nhds.2
  simp only [deriv_const',sub_zero] at hd
  have hr := hd.div ha.value one_ne_zero
  rw [div_one] at hr
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← normal_ratio e ho ht ((h.regular ht).differentiable (by simp) q)
    (h.polar.positive t ht q) hc]
  simp only [Pi.div_apply,div_right_comm]

theorem first_log (ho : ⟪q,d⟫ = 0) :
    Tendsto (fun t => fderiv ℝ (G t) q d / G t q) (𝓝[>] 0) (𝓝 (ampSlope R q d)) := by
  obtain ⟨c,b,hc,ha,-⟩ := formula h e
  exact first_limit (first_log_rate h e ho hc ha)

end
end PolarHeat.Stratum
