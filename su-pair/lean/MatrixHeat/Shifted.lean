/-
A pointwise bound from the paired moment estimate, using only
positivity, the convolution square and Haar invariance.
-/
import MatrixHeat.Paired

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem shifted_integral (hn : 0 < n) (ht : 0 < t) (A : Mat n) (g : SU n) :
    2 * exp (shiftValue A g) * density (t+t) g ≤ density t (1 : SU n) *
      (average hn (tiltTest A) t + average hn (tiltTest (partner A g)) t) := by
  let f := fun x => density t (g*x) * tiltTest A (g*x)
  let q := fun x => density t x * tiltTest (partner A g) x
  have hd := density_cont hn ht
  have hg : Continuous (fun x => g*x) := continuous_const.mul continuous_id
  have hi : Integrable f (haar hn) :=
    haar_integrable hn ((hd.mul (tilt_regular A).cont).comp hg)
  have hj : Integrable q (haar hn) :=
    haar_integrable hn (hd.mul (tilt_regular _).cont)
  have he : (∫ x, f x ∂haar hn) = average hn (tiltTest A) t :=
    integral_mul_left_eq_self (μ := haar hn) (fun x => density t x * tiltTest A x) g
  have hf : (∫ x, q x ∂haar hn) = average hn (tiltTest (partner A g)) t := rfl
  rw [← he,← hf,← product hn ht ht g,← integral_const_mul,← integral_add hi hj,← integral_const_mul]
  refine integral_mono ((haar_integrable hn (hd.mul (hd.comp hg))).const_mul _)
    ((hi.add hj).const_mul _) (fun x => paired_bound hn ht A g x)

theorem shifted_bound (hn : 0 < n) (ht : 0 < t) (A : Mat n) (g : SU n) :
    density (t+t) g ≤ density t (1 : SU n) * exp (growth A * t - shiftValue A g) := by
  have hf := tilt_average hn A ht
  have hg := tilt_average hn (partner A g) ht
  rw [partner_growth] at hg
  have hh := (shifted_integral hn ht A g).trans
    (mul_le_mul_of_nonneg_left (add_le_add hf hg) (density_nonneg hn ht 1))
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  linarith

end
end HeatKernel.FirstFoot.MatrixHeat
