/-
Differentiating a finite cosine series and taking its full trace.
-/
import PolarHeat.ReflectedWeights

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

namespace Packet
variable (A : Packet V)


lemma wave_smooth (v : V) : ContDiff ℝ ∞ (wave v) := by
  exact (contDiff_const.mul (innerSL ℝ v).contDiff).cos

lemma smooth : ContDiff ℝ ∞ A.poly :=
  ContDiff.sum fun v _ => contDiff_const.mul (wave_smooth v)

lemma line (x u v : V) : HasDerivAt (fun t : ℝ => 2*π*⟪u,x+t • v⟫) (2*π*⟪u,v⟫) 0 := by
  simp only [inner_add_right,real_inner_smul_right]
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ⟪u,v⟫).const_add ⟪u,x⟫).const_mul (2*π)

lemma derivative (x v : V) : fderiv ℝ A.poly x v =
    A.weight (fun w => -(2*π*⟪w,v⟫) * sin (2*π*⟪w,x⟫)) := by
  apply (fixed_line (A.smooth.differentiable (by simp) _) v).unique
  refine HasDerivAt.fun_sum (A := fun w t => A.c w * wave w (x+t • v)) (fun w _ => ?_)
  simpa [wave,mul_comm] using (line x w v).cos.const_mul (A.c w)

lemma diagonal (x v : V) : second A.poly x v v =
    A.weight (fun w => -(2*π)^2 * wave w x * ⟪v,w⟫^2) := by
  have he := fixed_second (show ContDiff ℝ 2 A.poly by simpa using contDiff_infty.mp A.smooth 2) x v v
  simp_rw [A.derivative] at he
  apply he.unique
  refine HasDerivAt.fun_sum
    (A := fun w t => A.c w * (-(2*π*⟪w,v⟫)*Real.sin (2*π*⟪w,x+t • v⟫))) (fun w _ => ?_)
  convert! ((line x w v).sin.const_mul (-(2*π*⟪w,v⟫))).const_mul (A.c w) using 1
  simp only [wave,zero_smul,add_zero,real_inner_comm v w]
  ring

lemma trace [FiniteDimensional ℝ V] (x : V) :
    (∑ i, let v := stdOrthonormalBasis ℝ V i; second A.poly x v v) =
    A.weight (fun w => -(2*π)^2 * wave w x * ‖w‖^2) := by
  simp only [diagonal,weight]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum,← mul_sum,OrthonormalBasis.sum_sq_inner_right]

end Packet
end
end PolarHeat.Harmonic
