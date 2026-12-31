/-
Continuous tests follow by uniform operator bounds and density.
-/
import PolarHeat.WeakDerivative

open Filter
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

variable {l : StrongDual ℝ V} {A : ℝ → StrongDual ℝ V} {s t : ℝ}

theorem bounded_difference {B : StrongDual ℝ V} (hb : ‖B‖ ≤ ‖l‖) (u v : V) :
    dist (B u) (B v) ≤ ‖l‖ * ‖u-v‖ := by
  rw [dist_eq_norm,← map_sub]
  exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem Limit.continuous {a : Scheme G l} (b : Limit a A) (d : Dense (D : Set V)) (v : V) :
    ContinuousOn (fun t => A t v) (Set.Ici 0) := by
  intro t ht
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε he
  let U := {w : V | ‖l‖ * ‖v-w‖ < ε/3}
  obtain ⟨w,hw,hw'⟩ := d.exists_mem_open (U:=U)
    (isOpen_lt (by fun_prop) continuous_const) ⟨v,by simpa [U] using div_pos he (by norm_num : (0:ℝ)<3)⟩
  have hm : ‖l‖ * ‖v-w‖ < ε/3 := hw'
  have h := (b.derivative d ht ⟨w,hw⟩).continuousWithinAt
  filter_upwards [Metric.tendsto_nhds.mp h _ (div_pos he (by norm_num : (0:ℝ)<3))] with s hs
  change dist (A s w) (A t w) < ε/3 at hs
  rw [dist_comm (A s v)]
  apply (dist_triangle _ (A t w) _).trans_lt
  have h₁ := bounded_difference (b.bound t) v w
  have h₂ := bounded_difference (b.bound s) v w
  rw [dist_comm (A s w)] at hs
  rw [dist_comm (A s v)] at h₂
  linarith only [hm,hs,h₁,h₂,dist_triangle (A t w) (A s w) (A s v)]

end
end PolarHeat.Riemann.Diffusion
