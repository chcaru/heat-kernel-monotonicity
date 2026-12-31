/-
Absorb a fixed positive normalization in an arbitrarily small part of the exponential slack, uniformly in the distance.
-/
import PolarHeat.LocalCovariantScale

open Filter Real
open scoped Topology
namespace PolarHeat.Riemann.Components

theorem absorb_scale {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r : ℝ,
      c * exp ((η/2-r)/(4*t)) ≤ exp ((η-r)/(4*t)) := by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < η/(8*c) by positivity)] with t ht r
  have hp : 0 < t := ht.1
  have hs := (lt_div_iff₀ (by positivity : 0 < 8*c)).mp ht.2
  have hl : c ≤ η/(8*t) := (le_div_iff₀ (by positivity : 0 < 8*t)).mpr (by linarith)
  have he := hl.trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end PolarHeat.Riemann.Components
