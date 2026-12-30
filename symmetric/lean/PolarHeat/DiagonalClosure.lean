/-
The diagonal graph is self-adjoint, and every intermediate linear domain is a core.
-/
import PolarHeat.PolarDiagonalGraph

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

variable [CompleteSpace H]

theorem closure_core (C : Set (H × H))
    (hc : C ⊆ MatrixGraph J S) (hz : (0,0) ∈ C)
    (ha : ∀ p ∈ C, ∀ q ∈ C, p+q ∈ C) (he : ∀ t, ∀ u ∈ S t, (u,(t:ℂ) • u) ∈ C) :
    closure C = MatrixGraph J S := by
  refine Set.Subset.antisymm (closure_minimal hc d.graph_closed) ?_
  rintro ⟨x,y⟩ h
  have ht : HasSum (fun t => (d.part x t,d.part y t)) (x,y) :=
    (d.expansion h.1).prodMk (d.expansion h.2.1)
  apply mem_closure_of_tendsto ht
  refine Eventually.of_forall fun a => ?_
  change ∑ t ∈ a, (d.part x t,d.part y t) ∈ C
  classical
  induction a using Finset.induction_on with
  | empty => rw [sum_empty];exact hz
  | @insert t a ht ih =>
    rw [sum_insert ht,d.project h t]
    exact ha _ (he t _ (d.part_mem x t)) _ ih

theorem symmetric (h : (x,y) ∈ MatrixGraph J S) (k : (u,v) ∈ MatrixGraph J S) :
    ⟪y,u⟫_ℂ = ⟪x,v⟫_ℂ := by
  have hy : Tendsto (fun a : Finset ℝ => ∑ t ∈ a, d.part y t) atTop (𝓝 y) := d.expansion h.2.1
  have hx : Tendsto (fun a : Finset ℝ => ∑ t ∈ a, d.part x t) atTop (𝓝 x) := d.expansion h.1
  apply tendsto_nhds_unique (hy.inner tendsto_const_nhds)
  apply (hx.inner tendsto_const_nhds).congr'
  refine Eventually.of_forall fun a => ?_
  dsimp only
  rw [sum_inner,sum_inner]
  refine sum_congr rfl fun t _ => ?_
  rw [d.project h t,inner_smul_left,Complex.conj_ofReal]
  exact k.2.2 _ _ (d.part_mem x t)

theorem selfadjoint (hx : x ∈ J) (hy : y ∈ J) :
    (x,y) ∈ MatrixGraph J S ↔
    ∀ u v, (u,v) ∈ MatrixGraph J S → ⟪v,x⟫_ℂ = ⟪u,y⟫_ℂ := by
  refine ⟨fun h _ _ k => d.symmetric k h,fun h => ⟨hx,hy,?_⟩⟩
  intro t u hu
  have he := h _ _ (d.pair_mem hu)
  rw [inner_smul_left,Complex.conj_ofReal] at he
  exact he.symm

end Diagonal

end
end PolarHeat.Harmonic
