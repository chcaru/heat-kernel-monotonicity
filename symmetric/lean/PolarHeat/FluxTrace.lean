/-
The trace of the weighted antisymmetric flux equals the difference of two radial equations.
-/
import PolarHeat.PeriodicFlux

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


variable [FiniteDimensional ℝ V] {f g : V → ℝ}

lemma drift_sum (R : ι → Factor V) (F : StrongDual ℝ V) (x : V) :
    (∑ i, let v := stdOrthonormalBasis ℝ V i; drift R x v * F v) =
    ∑ i, (R i).m * π * cot ((R i).phase x) * F (R i).a := by
  simp only [drift,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [← mul_sum]
  have h := congrArg (fun v => F v) ((stdOrthonormalBasis ℝ V).sum_repr (R i).a)
  simp only [map_sum,map_smul,smul_eq_mul,OrthonormalBasis.repr_apply_apply,
    real_inner_comm (R i).a] at h
  rw [h]

lemma trace_sum (R : ι → Factor V) (f g : V → ℝ) (x : V) :
    (∑ i, let v := stdOrthonormalBasis ℝ V i; term R f g v x - term R g f v x) =
    f x * radialOp R g x - g x * radialOp R f x := by
  simp only [term,mul_comm (fderiv ℝ g _ _),add_sub_add_right_eq_sub,sum_sub_distrib,← mul_sum,
    sum_add_distrib]
  rw [drift_sum,drift_sum];rfl
end
end PolarHeat.Harmonic
