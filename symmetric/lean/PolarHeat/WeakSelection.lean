/-
A single time-step ultrafilter selects pointwise limits for all bounded families of functionals.
-/
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.ProperSpace.Real

open Filter
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

def mesh := Ultrafilter.of (𝓝[>] (0:ℝ))

theorem mesh_le : (mesh : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _

theorem weak_selection (L : ℝ → StrongDual ℝ V) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ h, ‖L h‖ ≤ M) :
    ∃ A : StrongDual ℝ V, ‖A‖ ≤ M ∧
      ∀ v, Tendsto (fun h => L h v) (mesh : Filter ℝ) (𝓝 (A v)) := by
  have hc (v : V) : ∃ a : ℝ, ‖a‖ ≤ M*‖v‖ ∧
      Tendsto (fun h => L h v) (mesh : Filter ℝ) (𝓝 a) := by
    have hp : (↑(mesh.map fun h => L h v) : Filter ℝ) ≤ 𝓟 (Metric.closedBall 0 (M*‖v‖)) := by
      rw [Ultrafilter.coe_map,le_principal_iff]
      apply Filter.mem_map.mpr
      refine Eventually.of_forall fun h => ?_
      change L h v ∈ Metric.closedBall (0:ℝ) _
      rw [Metric.mem_closedBall,dist_zero_right]
      exact ((L h).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hb h) (norm_nonneg _))
    obtain ⟨a,ha,he⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_closedBall _ _) _ hp
    rw [Metric.mem_closedBall,dist_zero_right] at ha
    exact ⟨a,ha,he⟩
  choose A hA he using hc
  let a : V →ₗ[ℝ] ℝ :=
    { toFun := A
      map_add' := fun u v => tendsto_nhds_unique (he (u+v))
        (by simpa only [map_add] using (he u).add (he v))
      map_smul' := fun c v => tendsto_nhds_unique (he (c • v))
        (by simpa only [map_smul,RingHom.id_apply,smul_eq_mul] using (he v).const_mul c) }
  exact ⟨a.mkContinuous M hA,a.mkContinuous_norm_le hM hA,he⟩

end
end PolarHeat.Riemann.Diffusion
