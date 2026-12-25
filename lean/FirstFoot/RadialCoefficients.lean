/-
The selected winding coefficient inherits the differential system and the vanishing conditions.
-/
import FirstFoot.RadialDiagonal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t : ℝ} {r d : ℕ}

def family (d : ℕ) (ht : 0 < t) (y : ℝ) (r k : ℕ) :=
  (curve_rep d r k y ht).choose.sign (d+1)

def coeff (d : ℕ) (ht : 0 < t) (y : ℝ) (r k : ℕ) (h : ℝ) :=
  (family d ht y r k).f h

def selected (d : ℕ) (ht : 0 < t) (y : ℝ) (r k : ℕ) (h : ℝ) :=
  coeff d ht y r k h 1

theorem fast (d : ℕ) (ht : 0 < t) (y : ℝ) (r k : ℕ) (h : ℝ) :
    Rapid (coeff d ht y r k h) :=
  (family d ht y r k).bound.rapid h

theorem represented (d : ℕ) (ht : 0 < t) (y : ℝ) (r k : ℕ) (h x : ℝ) :
    Wronskians.value 0 (coeff d ht y r k h) x = curve d r k y t (d+1) h x :=
  ((curve_rep d r k y ht).choose_spec (d+1) h x).symm

theorem add_value {a b : Coeff} (ha : Rapid a) (hb : Rapid b) (x : ℝ) :
    Wronskians.value 0 (a+b) x = Wronskians.value 0 a x + Wronskians.value 0 b x := by
  simp only [Wronskians.value,series_add ha hb,Complex.add_re]

theorem next_coeff (d : ℕ) (ht : 0 < t) (y : ℝ) (r k : ℕ) (h : ℝ) :
    (family d ht y r k).d h = coeff d ht y (r+1) k h + y • coeff d ht y r (k+1) h := by
  refine determine (c := 0) ((family d ht y r k).bound_d.rapid _)
    (rapid_add (fast _ _ _ _ _ _) (rapid_smul (fast _ _ _ _ _ _) _)) fun x => ?_
  rw [add_value (fast _ _ _ _ _ _) (rapid_smul (fast _ _ _ _ _ _) _),value_scale,
    represented,represented]
  apply (Mixed.series_deriv (family d ht y r k) 0 x h).unique
  exact (curve_deriv d r k y ht _ x h).congr_of_eventuallyEq
    (Eventually.of_forall fun u => represented d ht y r k u x)

theorem vanishes (ht : 0 < t) (y : ℝ) (hr : r < d) (k : ℕ) :
    coeff d ht y r k 0 = 0 := by
  have hz : Rapid (0 : Coeff) := by
    intro x
    simpa only [show stretch x 0 = 0 by funext i; simp [stretch]] using!
      (summable_zero (α := ℝ) (β := ℤ))
  refine determine (c := 0) (fast _ _ _ _ _ _) hz fun x => ?_
  rw [represented,curve,meet_zero _ _ _ _ _ hr,mul_zero]
  simp [Wronskians.value,series_real,totalSum,stretch]

theorem system (d : ℕ) (ht : 0 < t) (y : ℝ) : System d y (selected d ht y) := by
  constructor
  · intro r k h
    have hd := (family d ht y r k).deriv 1 h
    rw [next_coeff] at hd
    exact hd
  intro r hr k
  rw [selected,vanishes ht y hr]
  rfl

end Radial

end
end HeatKernel.FirstFoot
