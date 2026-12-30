/-
The displacement series converges absolutely and represents the Euclidean gradient.
-/
import PolarHeat.GaussianTrace
import Mathlib.Analysis.Calculus.Gradient.Basic

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

omit [IsZLattice ℝ L] in
theorem displacement_sum (L : Submodule ℤ V) [DiscreteTopology L] (hs : 0 < s) (q : V) :
    Summable fun z : L => bell s (q-z) • (q-(z:V)) := by
  apply Summable.of_norm
  refine (moments L q 1 hs).congr fun z => ?_
  rw [norm_smul,bell,Real.norm_of_nonneg (exp_pos _).le,pow_one,mul_comm]

omit [IsZLattice ℝ L] in
theorem theta_gradient (hs : 0 < s) (q : V) :
    (InnerProductSpace.toDual ℝ V).symm (dtheta L s q) =
      (-2*s) • ∑' z : L, bell s (q-z) • (q-(z:V)) := by
  have h := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.map_tsum
    (dbell_summable L hs q)
  rw [← (displacement_sum L hs q).tsum_const_smul]
  refine h.trans (tsum_congr fun z => ?_)
  change (InnerProductSpace.toDual ℝ V).symm (dbell s (z : V) q) = _
  rw [dbell,map_smul,LinearIsometryEquiv.symm_apply_apply,smul_smul]
end
end PolarHeat
