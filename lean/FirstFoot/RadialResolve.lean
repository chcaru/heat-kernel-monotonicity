/-
Resolve the simultaneous variation at the selected coefficient using the spatial derivative.
-/
import FirstFoot.RadialAnchor

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t : ℝ}

theorem space (d : ℕ) (ht : 0 < t) (y x : ℝ) :
    exp (-(y*x))*(bank (d+1) (d+1) y 1).slope t x =
      Wronskians.value 0 (D (Edge.coeff (d+1) t y) + y • Edge.coeff (d+1) t y) x := by
  let f := bank (d+1) (d+1) y 1
  have hv (u : ℝ) : Wronskians.value 0 (Edge.coeff (d+1) t y) u =
      exp (-(y*u))*f.eval t u := by
    rw [← restored d ht,anchor_value,Mixed.stripped_zero]
  have hd := value_deriv (Edge.coeff_rapid (d+1) ht y) 0 x
  have he := hd.unique (((((hasDerivAt_id' x).const_mul y).neg).exp.fun_mul
    (f.derivative ht x)).congr_of_eventuallyEq (Eventually.of_forall hv))
  rw [add_value (rapid_D (Edge.coeff_rapid _ ht _)) (rapid_smul (Edge.coeff_rapid _ ht _) _),
    value_scale,hv,he]
  simp only [Pi.neg_apply,f]
  ring

theorem joint_coeff (d : ℕ) (ht : 0 < t) (y : ℝ) :
    coeff d ht y d 1 0 + coeff d ht y (d+1) 0 0 =
      (-(2*t)) • (D (Edge.coeff (d+1) t y) + y • Edge.coeff (d+1) t y) := by
  have ha := Edge.coeff_rapid (d+1) ht y
  apply determine (c := 0) (rapid_add (fast _ _ _ _ _ _) (fast _ _ _ _ _ _))
    (rapid_smul (rapid_add (rapid_D ha) (rapid_smul ha _)) _)
  intro x
  rw [add_value (fast _ _ _ _ _ _) (fast _ _ _ _ _ _),represented,represented,value_scale,
    ← space d ht,curve,curve,add_zero,one_mul,zero_add,← mul_add,joint]
  ring

theorem joint_selected (d : ℕ) (ht : 0 < t) (y : ℝ) :
    selected d ht y (d+1) 0 0 =
      -(2*t)*(1+y)*Edge.coeff (d+1) t y 1 - selected d ht y d 1 0 := by
  have he := congrFun (joint_coeff d ht y) 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,D,Int.cast_one,one_mul] at he
  unfold selected
  linarith only [he]

def joined (d : ℕ) (ht : 0 < t) (y : ℝ) :=
  remove d (selected d ht y 0 0) (Edge.coeff (d+1) t y 1)

theorem joined_zero (d : ℕ) (ht : 0 < t) (y : ℝ) :
    joined d ht y 0 = Edge.coeff (d+1) t y 1 := by simp [joined,remove]

theorem joined_deriv (d : ℕ) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (joined d ht y)
      (((d+1)*y-1)*selected d ht y d 1 0 / (d+1) -
        (2*t)*(1+y)*Edge.coeff (d+1) t y 1 / (d+1)) 0 := by
  have hd := (system d ht y).derivative
  rw [joint_selected,show selected d ht y d 0 0 = Edge.coeff (d+1) t y 1 from
    congrFun (restored d ht y) 1] at hd
  apply hd.congr_deriv
  ring

end Radial

end
end HeatKernel.FirstFoot
