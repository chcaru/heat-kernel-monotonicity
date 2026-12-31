/-
A left grid approximation and a common weak limit on all nonnegative times.
-/
import PolarHeat.WeakSelection
import Mathlib.Algebra.Order.Floor.Ring

open Filter
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

theorem mesh_pos : ∀ᶠ h in (mesh : Filter ℝ), 0 < h :=
  (show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin).filter_mono mesh_le

theorem left_grid {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun h : ℝ => (⌊t/h⌋₊ : ℝ) * h) (mesh : Filter ℝ) (𝓝 t) := by
  have hh : Tendsto (fun x : ℝ => x) (mesh : Filter ℝ) (𝓝 0) :=
    tendsto_id.mono_left (mesh_le.trans nhdsWithin_le_nhds)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun x : ℝ => t-x) _ (𝓝 t) from by simpa using hh.const_sub t)
    tendsto_const_nhds
  · filter_upwards [mesh_pos] with x hx
    have he := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (t/x))
    linarith
  filter_upwards [mesh_pos] with x hx
  exact (le_div_iff₀ hx).mp (Nat.floor_le (div_nonneg ht hx.le))

end
end PolarHeat.Riemann.Diffusion
