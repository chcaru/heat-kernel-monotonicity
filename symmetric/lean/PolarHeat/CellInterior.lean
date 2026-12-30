/-
Open nearest cells stay away from all nonzero focal levels, even on walls through the pole.
-/
import PolarHeat.RootRestriction
import PolarHeat.IntegerRoots
import PolarHeat.JacobiFrame
import PolarHeat.ExtendPast

open Filter Real
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
open Deck PDE

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
   {L : Submodule ℤ V} {ι : Type} {R : ι → Factor V} {x : V}

lemma CentralForm.strip_bound (q : CentralForm R L) (hx : InCell L x) (i : ι) :
    |⟪(R i).a,x⟫| ≤ 1 := by
  have p := q.periods
  have hh := cell_iff.mp hx _ (L.neg_mem (q.lower (p.coroot i)))
  have hu := cell_iff.mp hx _ (q.lower (p.coroot i))
  rw [inner_neg_right,norm_neg] at hh
  rw [real_inner_smul_right,real_inner_comm (axis R i) x,norm_smul,Real.norm_of_nonneg two_pos.le,
    mul_pow,p.length,axis,real_inner_smul_left] at hh hu
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (inv_pos.mpr (p.pos_sq i)) <;> linarith

lemma CentralForm.strip_inside (q : CentralForm R L) {r : ℝ} (hr : 1 < r)
    (hx : InCell L (r • x)) (i : ι) : |⟪(R i).a,x⟫| < 1 := by
  have hh := q.strip_bound hx i
  rw [real_inner_smul_right,abs_mul,abs_of_pos (zero_lt_one.trans hr)] at hh
  by_contra! he
  nlinarith

lemma CentralForm.nonfocal (q : CentralForm R L) {r : ℝ} (hr : 1 < r)
    (hx : InCell L (r • x)) : JacobiFrame.Regular R x := by
  intro i
  have hu := abs_lt.mp (q.strip_inside hr hx i)
  by_cases he : π*⟪(R i).a,x⟫ = 0
  · simp [he]
  rw [sinc_of_ne_zero he]
  exact div_ne_zero (fun h => he ((sin_eq_zero_iff_of_lt_of_lt
    (by nlinarith [pi_pos,hu.1]) (by nlinarith [pi_pos,hu.2])).mp h)) he

lemma Single.beyond [FiniteDimensional ℝ V] [DiscreteTopology L]
    (h : Single L x) (hx : InCell L x) : ∃ r : ℝ, 1 < r ∧ InCell L (r • x) := by
  simpa using h.more (show Nearest L x 0 from hx)

end
end PolarHeat
