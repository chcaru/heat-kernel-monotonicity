/-
The closed graph determined by the coefficients on each orthogonal level.
-/
import PolarHeat.PolarSpectralExpansion

open Filter Finset
open scoped Topology InnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Submodule ℂ H} {S : ℝ → Submodule ℂ H}
    {x y u v : H} {s t : ℝ} {z : ℂ}

/-- Matrix coefficients for the action of a real scalar on each level. -/
def MatrixGraph (J : Submodule ℂ H) (S : ℝ → Submodule ℂ H) : Set (H × H) :=
  {p | p.1 ∈ J ∧ p.2 ∈ J ∧ ∀ t, ∀ u ∈ S t, ⟪u,p.2⟫_ℂ = (t:ℂ) * ⟪u,p.1⟫_ℂ}

namespace Diagonal
variable (d : Diagonal J S)
include d

lemma graph_closed : IsClosed (MatrixGraph J S) := by
  have he : MatrixGraph J S =
      (Prod.fst ⁻¹' (J : Set H)) ∩ (Prod.snd ⁻¹' (J : Set H)) ∩
      ⋂ t : ℝ, ⋂ u : S t, {p : H × H | ⟪u.val,p.2⟫_ℂ = (t:ℂ) * ⟪u.val,p.1⟫_ℂ} := by
    ext p
    simp only [MatrixGraph,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,SetLike.mem_coe,
      Set.mem_iInter,Subtype.forall,and_assoc]
  rw [he]
  exact ((d.closed.preimage continuous_fst).inter (d.closed.preimage continuous_snd)).inter
    (isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop))))

lemma pair_mem (hx : x ∈ S t) : (x,(t:ℂ) • x) ∈ MatrixGraph J S := by
  refine ⟨d.sub t hx,J.smul_mem _ (d.sub t hx),?_⟩
  intro s u hu
  dsimp only
  rw [inner_smul_right]
  by_cases he : s = t
  · rw [he]
  rw [d.orthogonal hu hx he,mul_zero,mul_zero]

lemma unique (h : (x,y) ∈ MatrixGraph J S) (k : (x,v) ∈ MatrixGraph J S) : y = v :=
  d.ext h.2.1 k.2.1 fun t u hu => (h.2.2 t u hu).trans (k.2.2 t u hu).symm

lemma project (h : (x,y) ∈ MatrixGraph J S) (t : ℝ) :
    d.part y t = (t:ℂ) • d.part x t := by
  have hm := (S t).sub_mem (d.part_mem y t) ((S t).smul_mem (t:ℂ) (d.part_mem x t))
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right,inner_smul_right,d.part_inner y hm,d.part_inner x hm,sub_eq_zero]
  exact h.2.2 _ _ hm

end Diagonal

end
end PolarHeat.Harmonic
