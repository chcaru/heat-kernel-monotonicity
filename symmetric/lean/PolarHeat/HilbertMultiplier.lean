/-
Bounded level multipliers map into the closed space with their prescribed coefficients.
-/
import PolarHeat.LevelMultiplier

open Filter Finset
open scoped Topology InnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Submodule ℂ H} {S : ℝ → Submodule ℂ H}
    {x y u v : H} {s t : ℝ} {z : ℂ}

namespace Diagonal
variable (d : Diagonal J S)
include d

variable [CompleteSpace H] {c : ℝ → ℂ} {C : ℝ}

theorem multiplier (hc : ∀ t, S t ≠ ⊥ → ‖c t‖ ≤ C) (hp : 0 < C) (x : H) :
    ∃ y ∈ J, ‖y‖ ≤ C * ‖x‖ ∧ ∀ t, ∀ u ∈ S t, ⟪u,y⟫_ℂ = c t * ⟪u,x⟫_ℂ := by
  obtain ⟨y,hy⟩ := d.multiplier_sum hc x
  have ht : Tendsto (fun a : Finset ℝ => ∑ t ∈ a, c t • d.part x t) atTop (𝓝 y) := hy
  refine ⟨y,d.closed.mem_of_tendsto ht (Eventually.of_forall fun a => ?_),
    le_of_tendsto ht.norm (Eventually.of_forall (d.multiplier_finite hc hp x)),?_⟩
  · exact J.sum_mem (fun t _ => J.smul_mem _ (d.sub t (d.part_mem x t)))
  intro t u hu
  apply tendsto_nhds_unique (tendsto_const_nhds.inner ht)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({t} : Finset ℝ)] with a ha
  rw [inner_sum,sum_eq_single_of_mem t (ha (mem_singleton_self t)),
    inner_smul_right,d.part_inner x hu]
  intro s _ he
  rw [inner_smul_right,d.orthogonal hu (d.part_mem x s) he.symm,mul_zero]

end Diagonal

end
end PolarHeat.Harmonic
