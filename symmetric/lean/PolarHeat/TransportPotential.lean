/-
Evaluate the actual polar radial operator on the leading amplitude as a difference of two potentials.
-/
import PolarHeat.LogHessian

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


open Triple
variable [FiniteDimensional ℝ V]

lemma squares (x : V) :
    ∑ i, ⟪x,stdOrthonormalBasis ℝ V i⟫^2 = ‖x‖^2 := by
  let b := stdOrthonormalBasis ℝ V
  simpa only [sq,real_inner_comm x,real_inner_self_eq_norm_sq] using b.sum_inner_mul_inner x x

lemma diagonal_sum (R : ι → Factor V) (p : ℝ → ℝ) (C : ℝ) (x : V) :
    ∑ i, diagonal R p C x (stdOrthonormalBasis ℝ V i) = traceTerm R p C x := by
  unfold diagonal traceTerm
  rw [sum_comm]
  simp only [← mul_sum,squares]

lemma Generic.ratio (h : Generic R x) :
    radialOp R (amp R) x / amp R x = pot R rt 0 x - pot R ct (π^2) x := by
  have hd : ∑ i, (R i).m * π * cot ((R i).phase x) * fderiv ℝ (amp R) x (R i).a =
      2 * amp R x * ⟪vector R ct x,vector R rt x-vector R ct x⟫ := by
    rw [vector_test,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [h.amp_direction,real_inner_comm (R i).a,Factor.phase,ct]
    ring
  unfold radialOp
  rw [hd]
  simp only [h.amp_second,← mul_sum,sum_add_distrib,sum_sub_distrib,squares,diagonal_sum]
  rw [div_eq_iff (show amp R x ≠ 0 from (exp_pos _).ne'),pot,pot,norm_sub_sq_real,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm (vector R rt x)]
  ring
end
end PolarHeat.ClassicalType
