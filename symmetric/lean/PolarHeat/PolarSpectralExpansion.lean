/-
The orthogonal level projections converge in norm on the full invariant Hilbert space.
-/
import PolarHeat.SpectralBessel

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

lemma ext (hx : x ∈ J) (hy : y ∈ J)
    (h : ∀ t, ∀ u ∈ S t, ⟪u,x⟫_ℂ = ⟪u,y⟫_ℂ) : x = y := by
  have ht : Set.EqOn (fun u => ⟪u,x⟫_ℂ) (fun u => ⟪u,y⟫_ℂ) (⨆ t, S t : Submodule ℂ H) := by
    intro v hv
    refine Submodule.iSup_induction S (motive := fun v => ⟪v,x⟫_ℂ = ⟪v,y⟫_ℂ)
      hv h (by simp) ?_
    intro a b ha hb
    rw [inner_add_left,inner_add_left,ha,hb]
  have hz : x-y ∈ (⨆ t, S t).topologicalClosure := d.total.symm ▸ J.sub_mem hx hy
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right,sub_eq_zero]
  exact ht.closure (by fun_prop) (by fun_prop) hz

lemma sum_mem (x : H) (a : Finset ℝ) : ∑ t ∈ a, d.part x t ∈ J :=
  J.sum_mem (fun t _ => d.sub t (d.part_mem x t))

variable [CompleteSpace H]

theorem expansion (hx : x ∈ J) : HasSum (d.part x) x := by
  obtain ⟨y,hy⟩ := d.summable x
  have h : y ∈ J := d.closed.mem_of_tendsto hy (Eventually.of_forall (d.sum_mem x))
  have he : y = x := by
    apply d.ext h hx
    intro t u hu
    have ht := (show Continuous (fun a : H => ⟪u,a⟫_ℂ) by fun_prop).continuousAt.tendsto.comp hy
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({t} : Finset ℝ)] with a ha
    exact (d.finite_inner x (ha (mem_singleton_self t)) hu).symm
  exact he ▸ hy

end Diagonal

end
end PolarHeat.Harmonic
