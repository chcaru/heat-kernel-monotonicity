/-
Reflection of each lift, including every space and turn derivative.
-/
import FirstFoot.IntegralTurn

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

theorem reverse_moment (σ k : ℕ) (y t x : ℝ) :
    moment σ k (-y) t x = (-1)^k * moment σ k y t (-x) := by
  rw [moment,moment,← (Equiv.neg ℤ).tsum_eq (fun i => Gaussian.atom σ k i (-y) t x),
    ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [Equiv.neg_apply,Gaussian.atom,wave,Int.natAbs_neg,Int.cast_neg]
  rw [show -(i:ℝ)+ -y= -(i+y) by ring,neg_sq,neg_mul,mul_neg,← neg_one_mul ((i:ℝ)+y),mul_pow]
  ring_nf

theorem reverse_column (σ r k : ℕ) (y t x : ℝ) :
    column σ (-y) t x r k = (-1)^r * ((-1)^k * column σ y t (-x) r k) := by
  induction r generalizing k with
  | zero => simp only [column,reverse_moment,pow_zero,one_mul]
  | succ r ih =>
    rw [column,column,act,act,ih,ih,ih]
    cases k <;> simp only [Nat.cast_zero,Nat.succ_sub_one,pow_succ] <;> ring

end Gaussian

end
end HeatKernel.FirstFoot
