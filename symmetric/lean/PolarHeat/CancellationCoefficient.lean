/-
Exact normalized derivative in the exceptional B3 case, independent of all choices of local expansion.
-/
import PolarHeat.FourCorrectionGroups
import PolarHeat.ContractedSlope
import PolarHeat.GrassmannianLimit

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff

variable {i j : Fin 9} (h : Data (n := 2) r 2 0 1 f R L)

open Stratum Riemann
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ} (H : StarFlow R G)
include h H

theorem Data.exact_derivative {c : ℝ} {b : ℝ → ℝ} (hc : 0 < c)
    (ha : Expansion (fun t s => scaledFace R G (point f 1 2) (direction f 1 2) t s /
      (c * amp R (point f 1 2 + s • direction f 1 2))) (fun _ => 1) b) :
    deriv b 0 = (405/4 - 27*√3/4*π - 6*π^2) / r ∧ 0 < deriv b 0 := by
  have he := h.nine_line H.central.toSimple
  rw [contracted_slope H he hc ha (h.corrected_limit H),h.zero_sum H.central.toSimple,sub_zero]
  exact ⟨by rw [Triple.formula],div_pos Triple.sign h.positive⟩

theorem Data.cancelled_slope :
    let q := point f 1 2
    let d := direction f 1 2
    Tendsto (fun t => (fderiv ℝ (G t) q d / G t q) / t)
      (𝓝[>] (0:ℝ)) (𝓝 ((405/4 - 27*√3/4*π - 6*π^2) / r)) := by
  have he := h.nine_line H.central.toSimple
  obtain ⟨c,b,hc,ha,-⟩ := Stratum.formula H he
  have hp := h.toChart.perpendicular (i := 1) (j := 2) (by decide) (by decide) (by decide)
  have hl := first_log_rate H he hp hc ha
  rw [(h.exact_derivative H hc ha).1] at hl
  have hz : ampSlope R (point f 1 2) (direction f 1 2) = 0 := by
    rw [h.slope (by decide) (by decide) (by decide)]
    norm_num
  simpa only [hz,sub_zero] using! hl

end
end PolarHeat.ClassicalType
