/-
Strict alcove inequalities place the point in the open coroot cell.
-/
import PolarHeat.WeylCoroots
import PolarHeat.SolveTransport

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType
open scoped ContDiff

omit [Fintype ι] in
lemma both.strict (h : CentralForm R L) (hx : Star R x) :
    ∀ v ∈ both R, 2 * ⟪x,v⟫ < ‖v‖ ^ 2 := by
  rintro _ ⟨i,rfl|rfl⟩
  · have h' := (abs_lt.mp (hx i)).2
    have hn := norm_pos_iff.mpr (h.nonzero i)
    rw [corootOf,real_inner_smul_right,norm_smul,
      Real.norm_of_nonneg (by positivity),mul_pow,real_inner_comm]
    field_simp
    linarith
  have h' := (abs_lt.mp (hx i)).1
  have hn := norm_pos_iff.mpr (h.nonzero i)
  rw [inner_neg_right,norm_neg,corootOf,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg (by positivity),mul_pow,real_inner_comm]
  field_simp
  linarith

theorem CentralForm.interior (h : CentralForm R L) (w : Weyl R) (hx : Star R x) :
    InCell (corootSpan R) x ∧ Single (corootSpan R) x := by
  rw [← both.span]
  have a := both.strict h hx
  have c := both.crystal h w
  have k := c.cell.mpr (fun v hv => (a v hv).le)
  refine ⟨k,0,k,?_⟩
  intro y hy
  by_contra hn
  obtain ⟨v,hv,he⟩ := c.active k hy hn
  exact (a v hv).ne he

lemma ClassicalType.Star.open {x : V} (h : Star R x) : ∀ᶠ y in 𝓝 x, Star R y := by
  unfold Star
  refine eventually_all.mpr fun i => ?_
  exact (continuousAt_const.inner continuousAt_id).abs.eventually (gt_mem_nhds (h i))
end
end PolarHeat
