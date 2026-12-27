/-
Differentiate the grouped series under a uniform summable bound.
-/
import SU4.Tail

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay

def profile (t s : ℝ) := (Weyl.kernel t (turns s)).re
def component (t : ℝ) (N : ℕ) (s : ℝ) := ∑ d ∈ shell N, d.term t s
def velocity (t : ℝ) (N : ℕ) (s : ℝ) := ∑ d ∈ shell N, d.slope t s
def initial (t s : ℝ) := ∑ i ∈ range 3, velocity t i s

variable {t : ℝ}

theorem series (ht : 3/2 ≤ t) (s : ℝ) :
    HasSum (fun N => component t N s) (profile t s) := by
  have h : HasSum (fun d : Label => d.term t s) (profile t s) :=
    (indexed (by linarith : 0 < t) (turns_sum s)).congr_fun fun d => d.term_eq t s
  exact grouped h

theorem derivative (t : ℝ) (N : ℕ) (s : ℝ) :
    HasDerivAt (component t N) (velocity t N s) s :=
  HasDerivAt.fun_sum fun d _ => d.term_diff t s

lemma early_abs (ht : 3/2 ≤ t) (s : ℝ) (d : Label) : |d.slope t s| ≤ d.major := by
  have hp := d.pos
  have hq := q_pos
  have hv := amp_pos t
  rw [Label.slope,Label.weight,abs_mul,abs_of_pos (by positivity : 0 < d.D * q^d.P * amp t^d.P)]
  calc
    _ ≤ d.D * q^d.P * 1 * (d.D*(4.4*d.L)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hv.le (amp_top ht)) (by positivity))
        (d.eval_abs s) (abs_nonneg _) (by positivity)
    _ = _ := by rw [Label.major]; ring

theorem majorized (ht : 3/2 ≤ t) (N : ℕ) (s : ℝ) : ‖velocity t N s‖ ≤ mass N := by
  rw [norm_eq_abs,velocity]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => early_abs ht s d)

theorem diff (ht : 3/2 ≤ t) (s : ℝ) :
    HasDerivAt (profile t) (∑' N, velocity t N s) s := by
  have HH : profile t = fun z => ∑' N, component t N z :=
    funext fun z => (series ht z).tsum_eq.symm
  rw [HH]
  exact hasDerivAt_tsum summable_mass (derivative t) (majorized ht) (series ht 0).summable s

theorem series_diff (ht : 3/2 ≤ t) (s : ℝ) :
    _root_.deriv (profile t) s = initial t s + ∑' k : ℕ, velocity t (k+3) s := by
  have hs : Summable fun N => velocity t N s :=
    .of_norm_bounded summable_mass fun N => majorized ht N s
  rw [(diff ht s).deriv,← hs.sum_add_tsum_nat_add 3,initial]

end
end HeatKernel.FirstFoot.Witness
