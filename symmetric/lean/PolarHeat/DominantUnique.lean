/-
No two distinct dominant weights belong to a common Weyl orbit.
-/
import PolarHeat.DominantOrbit

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

lemma Dominant.nonneg (h : Dominant R q u) (hx : x ∈ cone R q) : 0 ≤ ⟪u,x⟫ := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | mem v hv => exact h v hv.1
  | add _ _ _ _ i j => rw [inner_add_right];exact add_nonneg i j
  | smul n _ _ ih =>
    rw [← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_right]
    exact mul_nonneg (Nat.cast_nonneg n) ih

lemma Dominant.equal (h : Dominant R q u) (hx : x-u ∈ cone R q) (he : ‖x‖ ≤ ‖u‖) :
    x = u := by
  have hi := h.nonneg hx
  rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm] at hi
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real]
  apply le_antisymm
  · linarith [pow_le_pow_left₀ (norm_nonneg x) he 2]
  rw [← norm_sub_sq_real]
  positivity

variable [Fintype ι]

theorem Dominant.unique (h : Dominant R q u) (p : CentralForm R L)
    (f : Oriented R q) (hu : integerOn L u) (g : group R) (hg : Dominant R q (g.val u)) :
    g.val u = u :=
  (hg.equal (h.lower p f hu g) (g.val.norm_map u).symm.le).symm

omit [Fintype ι] in
theorem group.root_mem (ha : a ∈ roots R) : reflect a ∈ group R := by
  obtain ⟨i,rfl|rfl⟩ := ha
  · exact (generator R i).property
  rw [ClassicalType.Band.neg_reflect]
  exact (generator R i).property

end
end PolarHeat.Harmonic
