/-
Bound the new minimizing cell by scaling it into the old one and apply compactness.
-/
import PolarHeat.BoundedTransversal
import PolarHeat.DoubleFlatCover

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

open Deck
namespace Bisector
variable {e d A B r m : ℝ} {f g a b : ℝ → ℝ}

omit [Fintype ι] in
lemma half_cell (h : InCell (doubled R L) x) :
    InCell (compactPeriods R L) (mid x) := by
  rw [cell_iff]
  intro y hy
  have hh := cell_iff.mp h _ (contains_double hy)
  rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg two_pos.le,mul_pow] at hh
  rw [mid,real_inner_smul_left]
  linarith

open Metric
omit [Fintype ι] in
theorem transversal [FiniteDimensional ℝ V] [DiscreteTopology L]
    {Y : Type} [MetricSpace Y] [CompactSpace Y]
    (p : CentralForm R L) (M : LocalFlats Y (compactPeriods R L)) (T : Transvection M) :
    ∃ (τ : Type) (_ : Fintype τ) (W : τ → V), Transversal L (doubled R L) W := by
  apply finite_transversal (doubled_sub.trans (periods_compact p).sub)
    (2*diam (Set.univ : Set Y))
  intro x hx
  have hh := (M.cell T.mem).mp (half_cell hx)
  have hu := hh.ge.trans (dist_le_diam_of_mem isCompact_univ.isBounded
    (Set.mem_univ _) (Set.mem_univ _))
  rw [mid,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hu
  linarith

end Bisector
end
end PolarHeat
