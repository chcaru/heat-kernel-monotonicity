/-
Spatial and turn derivatives introduce powers of opposite frequencies.
-/
import FirstFoot.DualBound

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {t : ℝ}

theorem term_turn (n r k : ℕ) (t v : ℝ) (j : ℤ) (y : ℝ) :
    HasDerivAt (fun z => term n r k z t v j) (term n (r+1) k y t v j) y := by
  have hd := (((hasDerivAt_id' y).sub_const v).ofReal_comp.const_mul (xi n j)).cexp
  refine (hd.const_mul ((-xi n j)^k * (xi n j)^r * bell n t j)).congr_deriv ?_
  simp only [term,Complex.ofReal_one,pow_succ]
  ring

theorem term_space (n r k : ℕ) (y t : ℝ) (j : ℤ) (v : ℝ) :
    HasDerivAt (fun z => term n r k y t z j) (term n r (k+1) y t v j) v := by
  have hd := (((hasDerivAt_id' v).const_sub y).ofReal_comp.const_mul (xi n j)).cexp
  refine (hd.const_mul ((-xi n j)^k * (xi n j)^r * bell n t j)).congr_deriv ?_
  simp only [term,Complex.ofReal_neg,Complex.ofReal_one,pow_succ]
  ring

theorem dual_turn (n r k : ℕ) (ht : 0 < t) (v y : ℝ) :
    HasDerivAt (fun z => dual n r k z t v) (dual n (r+1) k y t v) y :=
  hasDerivAt_tsum (g := fun j z => term n r k z t v j)
    (g' := fun j z => term n (r+1) k z t v j)
    (control_sum n (k+(r+1)) ht) (term_turn _ _ _ _ _)
    (fun j z => (term_norm _ _ _ z _ _ j).le) (dual_sum n r k y v ht) y

theorem dual_space (n r k : ℕ) (ht : 0 < t) (y v : ℝ) :
    HasDerivAt (dual n r k y t) (dual n r (k+1) y t v) v :=
  hasDerivAt_tsum (g := fun j z => term n r k y t z j)
    (g' := fun j z => term n r (k+1) y t z j)
    (control_sum n (k+1+r) ht) (term_space _ _ _ _ _)
    (fun j z => (term_norm _ _ _ _ _ z j).le) (dual_sum n r k y v ht) v

theorem poisson_turn (n r : ℕ) (ht : 0 < t) (v y : ℝ) :
    (weight t v : ℂ) * (column n y t (2*t*v) r 0 : ℂ) = dual n r 0 y t v := by
  induction r generalizing y with
  | zero => exact poisson n ht v y
  | succ r ih =>
    have he := (column_turn n 0 ht y (2*t*v) r).ofReal_comp.const_mul (weight t v:ℂ)
    exact he.unique ((dual_turn n r 0 ht v y).congr_of_eventuallyEq
      (Eventually.of_forall ih))

end DualHeat

end
end HeatKernel.FirstFoot
