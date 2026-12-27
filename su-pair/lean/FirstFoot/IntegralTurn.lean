/-
Adding an integer to the turn multiplies the moving column by a fixed sign.
-/
import FirstFoot.EdgeCoeff
import FirstFoot.SlideValue

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

theorem wave_add (σ : ℕ) (i p : ℤ) : wave σ (i+p) = wave σ i * wave σ p := by
  simp only [wave,mul_comm σ _,pow_mul,sign_add,mul_pow]

theorem wave_sq (σ : ℕ) (p : ℤ) : wave σ p * wave σ p = 1 := by
  rw [← sq,← sq_abs,wave_abs,one_pow]

theorem integral_moment (σ k : ℕ) (p : ℤ) (y t x : ℝ) :
    moment σ k (y+p) t x = wave σ p * moment σ k y t x := by
  rw [moment,moment,← (Equiv.addRight p).tsum_eq (fun i => Gaussian.atom σ k i y t x),
    ← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [Equiv.coe_addRight,Gaussian.atom,Gaussian.atom,wave_add,Int.cast_add,
    show (i:ℝ)+p+y = i+(y+p) by ring,← mul_assoc,← mul_assoc,
    ← mul_assoc, mul_comm (wave σ p) (wave σ i),mul_assoc (wave σ i) (wave σ p) (wave σ p),wave_sq,mul_one]

theorem integral_eval (m σ : ℕ) (p : ℤ) (y t x : ℝ) :
    (bank m σ (y+p) 1).eval t x = wave σ p * (bank m σ y 1).eval t x := by
  rw [trace_eval,trace_eval]
  let w := consecutive (m+1)
  change minorAt w (prepend (bank m σ (y+p) 0) σ (y+p) 0) t x =
    _ * minorAt w (prepend (bank m σ y 0) σ y 0) t x
  rw [expand w (has_lower m σ (y+p) 0),expand w (has_lower m σ y 0),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [pureColumn,bank,integral_moment]
  ring

end Gaussian

end
end HeatKernel.FirstFoot
