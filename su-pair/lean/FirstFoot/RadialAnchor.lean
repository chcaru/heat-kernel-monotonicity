/-
The restored column and the next turn derivative have exactly the original winding normalization.
-/
import FirstFoot.RadialCoefficients

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t : ℝ}

theorem anchor_value (d : ℕ) (ht : 0 < t) (y : ℝ) (k : ℕ) (x : ℝ) :
    Wronskians.value 0 (coeff d ht y d k 0) x =
      exp (-(y*x)) * Mixed.stripped (d+1) (d+1) y t x k := by
  rw [represented,curve,add_zero,one_mul,zero_add,meet]

theorem restored (d : ℕ) (ht : 0 < t) (y : ℝ) :
    coeff d ht y d 0 0 = Edge.coeff (d+1) t y := by
  apply determine (c := 0) (fast _ _ _ _ _ _) (Edge.coeff_rapid _ ht _)
  intro x
  have hs : HasSum (stretch x (Edge.coeff (d+1) t y))
      (exp (-(y*x))*(bank (d+1) (d+1) y 1).eval t x) := by
    refine ((Edge.coeff_spec (d+1) ht y x).mul_left (exp (-(y*x)))).congr_fun fun j => ?_
    rw [stretch,← mul_assoc,← exp_add]
    congr 2
    ring
  rw [anchor_value,Mixed.stripped_zero,Wronskians.value,series_real,Complex.ofReal_re,
    sub_zero,totalSum,hs.tsum_eq]

theorem next_turn (d : ℕ) (ht : 0 < t) (y : ℝ) :
    recenter 0 (coeff d ht y d 1 0) = (coefficients (d+1) 1 (d+1) ht 0).d y := by
  apply determine (c := 0) (((family d ht y d 1).center 0).bound.rapid 0)
    ((coefficients (d+1) 1 (d+1) ht 0).bound_d.rapid _)
  intro x
  change Wronskians.value 0 (recenter 0 (coeff d ht y d 1 0)) x = _
  rw [recenter_value,anchor_value,Mixed.byTime_value _ _ _ 0 _ _ ht,
    Mixed.byTime_change _ _ _ _ ht,← mul_assoc,← exp_add,← mul_assoc,← exp_add,
    show -x + -(y*x) + (y+1)*x = 0 by ring,exp_zero,one_mul]

theorem restored_deriv (d : ℕ) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun z => Edge.coeff (d+1) t z 1) (selected d ht y d 1 0) y := by
  have hd := (coefficients (d+1) 1 (d+1) ht 0).deriv 0 y
  have he : (fun u => (coefficients (d+1) 1 (d+1) ht 0).f u 0) =
      fun u => Edge.coeff (d+1) t u 1 := by
    funext u
    simpa only [zero_add,middle] using (Edge.coeff_eq (d+1) ht u 0).symm
  rw [he,← next_turn,recenter,mul_zero,exp_zero,one_mul,zero_add] at hd
  exact hd

end Radial

end
end HeatKernel.FirstFoot
