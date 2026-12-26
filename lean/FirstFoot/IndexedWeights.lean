/-
The shifted coefficient at index i is A_{i+p+1}/A_{p+1} times the real exponential tilt.
-/
import FirstFoot.ShiftSign
import FirstFoot.IndexedTurn

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {t : ℝ}

def weightsFrom (m p : ℕ) (ht : 0 < t) (y x : ℝ) : Coeff :=
  (middle m ht y p)⁻¹ • stretch x (slide p (middle m ht y))

def tailFrom (m p : ℕ) (ht : 0 < t) (D x h : ℝ) := stein (weightsFrom m p ht (D+h) x)

theorem moved_weights (m p : ℕ) (ht : 0 < t) (c y x h : ℝ) :
    atRadius (x-c) (((coefficients m 1 (m+1) ht c).move p).normal y h) =
      weightsFrom m p ht (y+h) x := by
  change atRadius (x-c)
    ((slide p ((coefficients m 1 (m+1) ht c).f (y+h)) 0)⁻¹ •
      slide p ((coefficients m 1 (m+1) ht c).f (y+h))) = _
  have hs : -((-1:ℝ)^(p:ℤ).natAbs) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  rw [coefficient_flip,opposite_slide,normalize_twist hs,bound_smul,atRadius,twist_stretch,
    twist_twice,coefficient_tilt m 1 m ht c]
  funext i
  let f := middle m ht (y+h)
  change (exp (((0:ℤ)+p:ℤ)*c)*f (0+p))⁻¹ *
    (exp (i*(x-c)) * (exp (((i+p:ℤ):ℝ)*c) * f (i+p))) = (f p)⁻¹ * (exp (i*x)*f (i+p))
  rw [zero_add,mul_inv_rev,← exp_neg]
  push_cast
  have he : exp (-(p*c))*exp (i*(x-c))*exp (((i:ℝ)+p)*c) = exp (i*x) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  rw [← he]
  ring

theorem tailFrom_first (m : ℕ) (ht : 0 < t) (y x : ℝ) :
    tailFrom m 0 ht y x = tauAt m ht y x := by
  funext h
  simp [tailFrom,tauAt,weightsFrom,weights,show slide 0 (middle m ht (y+h)) =
    middle m ht (y+h) by funext i; simp [slide]]

end Gaussian

end
end HeatKernel.FirstFoot
