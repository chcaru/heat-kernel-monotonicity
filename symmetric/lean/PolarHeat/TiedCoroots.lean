/-
At a tie in the coroot cell, even at a corner, a shift is a finite Weyl action.
-/
import PolarHeat.RealDominantOrbit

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

namespace Alcove

variable [Fintype ι]

lemma wall_orbit (f : Arrangement R) (hv : v ∈ both R)
    (he : 2 * ⟪x,v⟫ = ‖v‖ ^ 2) : x-v ∈ orbit R x := by
  obtain ⟨a,ha,rfl⟩ : ∃ a ∈ roots R, v = corootOf a := by
    obtain ⟨i,rfl|rfl⟩ := hv
    · exact ⟨_,⟨i,Or.inl rfl⟩,rfl⟩
    exact ⟨_,⟨i,Or.inr rfl⟩,by simp [corootOf]⟩
  have hn := norm_pos_iff.mpr (f.ne ha)
  have hp : ⟪x,a⟫ = 1 := by
    rw [corootOf,real_inner_smul_right,norm_smul,Real.norm_of_nonneg (by positivity),
      mul_pow] at he
    field_simp at he
    linarith
  refine ⟨⟨reflect a,group.root_mem ha⟩,?_⟩
  change reflect a x = _
  rw [reflected,hp,one_smul]

lemma tie (f : Arrangement R) (hx : InCell (corootSpan R) x)
    (hy : y ∈ corootSpan R) (he : 2 * ⟪x,y⟫ = ‖y‖^2) : x-y ∈ orbit R x := by
  rw [← both.span] at hx hy
  have c := both.crystal (central f) f.inv
  have h := c.cell.mp hx
  clear hx
  have hs := c.decompose hy
  clear hy
  induction hs with
  | empty => rw [sub_zero]; exact orbit_self R x
  | @step v w hv hw hp ih =>
    rw [inner_add_right,norm_add_sq_real] at he
    have hv' := h v hv
    have hw' := hw.bound h
    have hew : 2 * ⟪x,w⟫ = ‖w‖ ^ 2 := by linarith
    rw [add_comm,← sub_sub]
    apply orbit_trans (ih hew)
    apply wall_orbit f hv
    rw [inner_sub_left,real_inner_comm v w]
    linarith

theorem same_cell (f : Arrangement R) (hx : InCell (corootSpan R) x)
    (hy : InCell (corootSpan R) y) (he : x-y ∈ corootSpan R) : y ∈ orbit R x := by
  have hn : Nearest (corootSpan R) x (x-y) := by
    refine ⟨he,fun v hv => ?_⟩
    have h := hy.2 _ ((corootSpan R).sub_mem hv he)
    rw [sub_zero,sub_sub_eq_add_sub,add_sub_cancel] at h
    rwa [sub_sub_cancel]
  simpa using tie f hx he ((hx.nearest_iff he).mp hn)

end Alcove

end
end PolarHeat.Harmonic
