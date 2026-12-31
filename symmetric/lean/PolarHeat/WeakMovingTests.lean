/-
Pair the weak solution with moving continuous tests and differentiate with no strong derivative on the dual.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import PolarHeat.DualEvolution

open Filter
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

variable {l : StrongDual ℝ V} {A : ℝ → StrongDual ℝ V} {s t : ℝ}

namespace Evolution
variable (b : Evolution G l A)
include b

theorem pair {ι : Type*} {p : Filter ι} {t : ℝ} (ht : 0 ≤ t) {w : ι → ℝ}
    {u : ι → V} {v : V} (hw : Tendsto w p (𝓝[Set.Ici 0] t)) (hu : Tendsto u p (𝓝 v)) :
    Tendsto (fun i => A (w i) (u i)) p (𝓝 (A t v)) := by
  apply tendsto_of_tendsto_of_dist (((b.weak v).continuousWithinAt ht).tendsto.comp hw)
  have he := (tendsto_iff_dist_tendsto_zero.mp hu).const_mul ‖l‖
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun i => dist_nonneg) (fun i => ?_)
  rw [dist_comm,dist_eq_norm (u i)]
  exact bounded_difference (b.bound _) _ _

theorem differentiate (ht : 0 < t) {f : ℝ → V} {v : V} (hf : HasDerivAt f v t)
    (u : D) (he : f t = u.val) :
    HasDerivAt (fun s => A s (f s)) (A t (G u) + A t v) t := by
  have hw : Tendsto (fun s => s) (𝓝[≠] t) (𝓝[Set.Ici 0] t) :=
    by rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds ht)]; exact nhdsWithin_le_nhds
  have hh := b.pair ht.le hw (hasDerivAt_iff_tendsto_slope.mp hf)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((hasDerivAt_iff_tendsto_slope.mp (b.derivative ht u)).add hh).congr'
  refine Eventually.of_forall fun s => ?_
  simp only [slope_def_module,map_smul,map_sub,smul_eq_mul,he]
  ring

end Evolution

end
end PolarHeat.Riemann.Diffusion
