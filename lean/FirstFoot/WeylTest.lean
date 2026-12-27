/-
Integrate the absolutely convergent alternating series with a
Fourier test function. The majorant is independent of the turns.
-/
import FirstFoot.WeylCube
import FirstFoot.WeylExpansionPlain

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

def test (b : Fin n) (t : ℝ) (p m : Fin n → ℤ) (x : Vec n) :=
  weight t m * wave (relative b m - relative b p) x

theorem test_norm (b : Fin n) (t : ℝ) (p m : Fin n → ℤ) (x : Vec n) :
    ‖test b t p m x‖ = ‖weight t m‖ := by simp [test,wave_norm]

theorem test_cont (b : Fin n) (t : ℝ) (p m : Fin n → ℤ) :
    Continuous (test b t p m) := by
  unfold test wave oscillation
  fun_prop

theorem test_int (b : Fin n) (t : ℝ) (p m : Fin n → ℤ) :
    Integrable (test b t p m) (cube n) :=
  Integrable.of_bound (test_cont b t p m).aestronglyMeasurable ‖weight t m‖
    (ae_of_all _ fun x => (test_norm b t p m x).le)

theorem test_integral (b : Fin n) (t : ℝ) (p m : Fin n → ℤ) :
    (∫ x, test b t p m x ∂cube n) =
      if relative b m = relative b p then weight t m else 0 := by
  simp only [test,integral_const_mul,wave_integral,sub_eq_zero]
  split <;> simp

theorem test_series (b : Fin n) (t : ℝ) (h : ℤ) (p : Fin n → ℤ) (x : Vec n) :
    series t (chart b x) h * conj (wave p (chart b x)) =
      ∑' m : Fiber n h, test b t p m.val x := by
  simp only [series,← tsum_mul_right,mul_assoc,waves_chart,test]

theorem test_series_int (b : Fin n) (ht : 0 < t) (h : ℤ) (p : Fin n → ℤ) :
    Integrable (fun x => series t (chart b x) h * conj (wave p (chart b x))) (cube n) := by
  simp only [test_series]
  have hs := (weight_sum (n := n) ht h).norm
  have hc := continuous_tsum (fun m : Fiber n h => test_cont b t p m.val) hs
    (fun m x => (test_norm b t p m.val x).le)
  refine Integrable.of_bound hc.aestronglyMeasurable (∑' m : Fiber n h, ‖weight t m.val‖)
    (ae_of_all _ fun x => ?_)
  have he : Summable (fun m : Fiber n h => ‖test b t p m.val x‖) := by
    simp only [test_norm]; exact hs
  simpa only [test_norm] using norm_tsum_le_tsum_norm he

theorem test_series_integral (b : Fin n) (ht : 0 < t) (h : ℤ) (p : Fin n → ℤ) :
    (∫ x, series t (chart b x) h * conj (wave p (chart b x)) ∂cube n) =
      ∑' m : Fiber n h, if relative b m.val = relative b p then weight t m.val else 0 := by
  let F := fun m : Fiber n h => test b t p m.val
  have hs : Summable (fun m => ∫ x, ‖F m x‖ ∂cube n) := by
    simpa [F,test_norm] using (weight_sum (n := n) ht h).norm
  have he := hasSum_integral_of_summable_integral_norm (F := F)
    (fun m => test_int b t p m.val) hs
  simpa only [F,test_series,test_integral] using he.tsum_eq.symm

end
end HeatKernel.FirstFoot.Weyl
