/-
Two real transforms share positive coefficients. The second weights them by the compensated score.
-/
import FirstFoot.SliceScale
import FirstFoot.SharpSpread

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {t y : ℝ} {d j : ℕ}

def term (d j : ℕ) (y t : ℝ) (k : ℤ) :=
  factor d j t * Sharp.mass (d+j) t y (tilt d j 0 t) k

def score (m : ℕ) (y t : ℝ) (k : ℤ) := SlopeLimit.level m t y k + 2*t*y

def alpha (j : ℕ) (s : ℝ) (k : ℤ) := exp (((k:ℝ)-j)*s)

theorem exponential (d j : ℕ) (s y : ℝ) (ht : 0 < t) (k : ℤ) :
    alpha j s k * term d j y t k =
      factor d j t * exp (-(j*s)) * Sharp.mass (d+j) t y (tilt d j s t) k := by
  rw [alpha,term,Sharp.mass,Sharp.mass]
  have he : exp (((k:ℝ)-j)*s) * exp ((y^2 + k*tilt d j 0 t)*t) =
      exp (-(j*s)) * exp ((y^2 + k*tilt d j s t)*t) := by
    rw [← exp_add,← exp_add]
    congr 1
    unfold tilt
    field_simp
    ring
  linear_combination (factor d j t * Edge.coeff (d+j) t y k)*he

theorem total_sum (d j : ℕ) (s y : ℝ) (ht : 0 < t) :
    HasSum (fun k => alpha j s k * term d j y t k) (total d j y s t) :=
  ((Sharp.mass_sum (d+j) ht y (tilt d j s t)).mul_left _).congr_fun
    (exponential d j s y ht)

theorem tangent_sum (s : ℝ) (hm : 0 < d+j) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    HasSum (fun k => score (d+j) y t k * (alpha j s k * term d j y t k))
      (tangent d j y s t) := by
  have h := (Sharp.level_sum hm ht hy hu (tilt d j s t)).add
    ((Sharp.mass_sum (d+j) ht y (tilt d j s t)).mul_left (2*t*y))
  refine (h.mul_left _).congr_fun fun k => ?_
  rw [exponential d j s y ht,score]
  ring

theorem term_pos (hm : 0 < d+j) (hy : 0 < y) (hu : y < 1) :
    ∀ᶠ t in atTop, ∀ k, 0 < term d j y t k := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(total_limit d j 0 hy hu).eventually
    (lt_mem_nhds (leading_pos d j hy hu))] with t ht h
  have he : 0 ≤ Sharp.value (d+j) y (tilt d j 0 t) t :=
    (Sharp.mass_sum _ ht _ _).nonneg fun k => (Sharp.mass_pos hm ht hy hu k _).le
  simp only [total,mul_zero,neg_zero,exp_zero,mul_one] at h
  exact fun k => mul_pos (pos_of_mul_pos_left h he) (Sharp.mass_pos hm ht hy hu k _)

end SliceLimit

end
end HeatKernel.FirstFoot
