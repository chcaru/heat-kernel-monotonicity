/-
Compute the ambient dimension by tracing the Jacobi projections.
-/
import PolarHeat.FlatTraceFrame
import PolarHeat.JacobiFrame

open Filter Real Module Finset Submodule
open scoped Topology RealInnerProductSpace

namespace PolarHeat.JacobiFrame
noncomputable section
open PDE
attribute [local instance] normed inner finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Fintype ι]
    {Q : ι → Factor V} (J : JacobiFrame Q) {x : V} {w : J.E}

open SymmetricPair

lemma projection_sum {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] (S : Submodule ℝ T) :
    ∑ i, ‖S.starProjection (stdOrthonormalBasis ℝ T i)‖^2 = (finrank ℝ S : ℝ) := by
  have hh (y : T) : ‖S.starProjection y‖ ^ 2 =
      ∑ i, ⟪orthoVector S i,y⟫ * ⟪y,orthoVector S i⟫ := by
    have hs : S.starProjection (S.starProjection y) = S.starProjection y :=
      starProjection_eq_self_iff.mpr (S.orthogonalProjectionOnto y).property
    rw [← real_inner_self_eq_norm_sq,← S.inner_starProjection_left_eq_right,hs,
      real_inner_comm,← sum_ortho,inner_sum]
    simp only [real_inner_smul_right]
  simp_rw [hh]
  rw [sum_comm]
  simp only [OrthonormalBasis.sum_inner_mul_inner,real_inner_self_eq_norm_sq,ortho_norm,one_pow,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem dimension [FiniteDimensional ℝ V] :
    (finrank ℝ J.E : ℝ) = finrank ℝ V + ∑ i, (Q i).m := by
  let e := stdOrthonormalBasis ℝ J.E
  have h := Finset.sum_congr (s₁ := univ) rfl fun i _ => J.resolve (e i)
  rw [sum_add_distrib,sum_comm (f := fun i j => ‖(J.root j).starProjection (e i)‖ ^ 2)] at h
  have hf : finrank ℝ J.axis.toLinearMap.range = finrank ℝ V :=
    J.axis.equivRange.toLinearEquiv.finrank_eq.symm
  simpa only [e,OrthonormalBasis.norm_eq_one,one_pow,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,projection_sum,J.rank,hf] using h

end
end PolarHeat.JacobiFrame
