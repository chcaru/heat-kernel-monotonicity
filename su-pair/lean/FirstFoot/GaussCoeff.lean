/-
The unique Laurent coefficients of the raw determinant with the winding origin moved to one.
-/
import FirstFoot.GaussNormal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {t : ℝ} (m r σ : ℕ) (ht : 0 < t)

/-- Label j denotes the Laurent power j+1. At c = 0 the coefficients
are unweighted. At c the weight is exp(c j). -/
def coefficients (c : ℝ) : Series := ((expansion m r ht).choose.sign σ).center c

theorem coefficient_value (c y x : ℝ) :
    (bank m σ y r).eval t x =
      exp ((r*y+1)*x)*value c ((coefficients m r σ ht c).f y) x := by
  change _ = _ * value c (recenter c (signed σ ((expansion m r ht).choose.f y))) x
  rw [(expansion m r ht).choose_spec σ y x,recenter_value,← mul_assoc,← exp_add]
  congr 2
  ring

theorem coefficient_unique (c y : ℝ) {a : Coeff} (ha : Rapid a)
    (he : ∀ x, (bank m σ y r).eval t x = exp ((r*y+1)*x)*value c a x) :
    (coefficients m r σ ht c).f y = a := by
  refine determine (c := c) ((coefficients m r σ ht c).bound.rapid _) ha fun x => ?_
  exact mul_left_cancel₀ (exp_pos _).ne' ((coefficient_value m r σ ht c y x).symm.trans (he x))

theorem coefficient_tilt (c y : ℝ) :
    (coefficients m r σ ht c).f y = stretch c ((coefficients m r σ ht 0).f y) := by
  funext j
  simp [coefficients,Series.center,recenter,stretch]

theorem coefficient_flip (c y : ℝ) :
    (coefficients m r (σ+1) ht c).f y = -twist ((coefficients m r σ ht c).f y) := by
  funext j
  simp only [coefficients,Series.center,Series.sign,recenter,sign_next,twist,Pi.neg_apply]
  rw [sign_add]
  simp
  ring

theorem coefficient_period (c y : ℝ) :
    (coefficients m r (σ+2) ht c).f y = (coefficients m r σ ht c).f y := by
  simp only [coefficients,Series.center,Series.sign,sign_period]

theorem coefficient_rev (c y : ℝ) :
    (coefficients m r σ ht c).f y = -twist ((coefficients m r (σ+1) ht c).f y) := by
  rw [← coefficient_period m r σ ht c y,coefficient_flip m r (σ+1)]

end Gaussian

end
end HeatKernel.FirstFoot
