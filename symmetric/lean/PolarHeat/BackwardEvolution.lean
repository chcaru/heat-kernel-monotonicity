/-
Step a functional forward using the backward difference on test functions.
-/
import PolarHeat.WeakImplicitStep

open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

structure Dissipative {D : Submodule ℝ V} (G : D →ₗ[ℝ] V) : Prop where
  estimate : ∀ {h : ℝ}, 0 ≤ h → ∀ u : D, ‖u‖ ≤ ‖(D.subtype - h • G) u‖

theorem Dissipative.step (q : Dissipative G) (hh : 0 ≤ h) (l : StrongDual ℝ V) :
    ∃ m : StrongDual ℝ V, ‖m‖ ≤ ‖l‖ ∧ ∀ u : D, m u.val - l u.val = h * m (G u) := by
  let B := D.subtype - h • G
  have hi : Function.Injective B := by
    intro u v e
    have hu : ‖u-v‖ ≤ ‖B (u-v)‖ := q.estimate hh _
    rw [map_sub,e,sub_self,norm_zero] at hu
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hu)
  let r : StrongDual ℝ D := l.comp D.subtypeL
  have hr : ‖r‖ ≤ ‖l‖ := r.opNorm_le_bound (norm_nonneg _) (fun u => l.le_opNorm u.val)
  obtain ⟨m,hb,he⟩ := dual_step B (q.estimate hh) hi r
  refine ⟨m,hb.trans hr, fun u => ?_⟩
  have e : m (u.val - h • G u) = l u.val := he u
  rw [map_sub,map_smul,smul_eq_mul] at e
  linarith only [e]

end
end PolarHeat.Riemann.Diffusion
