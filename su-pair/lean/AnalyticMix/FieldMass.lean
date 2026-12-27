/-
The norm of each summand at the identity is its real part. Use the
on-diagonal heat kernel to bound the absolute spectral mass.
-/
import MatrixHeat.Series

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {M : Mat n}

theorem mode_mass (t : ℝ) (m : Fin n → ℤ) :
    ‖Weyl.summand t 0 m‖ = (Weyl.summand t 0 m).re := by
  let x := (∏ i, ∏ j ∈ Ioi i, ((m i:ℝ) - m j)) / factorials n
  have hx : dimension m = (x:ℂ) := by
    simp only [dimension,vandermonde_product,x,Complex.ofReal_div,Complex.ofReal_prod,
      Complex.ofReal_sub,Complex.ofReal_intCast]
  have hm : Weyl.summand t 0 m = ((x^2 * exp (-t * casimir m):ℝ):ℂ) := by
    rw [Weyl.summand,character_origin,hx,Complex.ofReal_mul,Complex.ofReal_pow,pow_two]
  rw [hm,Complex.norm_real,Complex.ofReal_re,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem sector_mass (ht : 0 < t) (h : ℤ) :
    HasSum (fun m : Fiber n h => ‖Weyl.summand t 0 m.val‖) (Weyl.sector t (0:Vec n) h).re :=
  (Complex.hasSum_re (Weyl.summable ht (0:Vec n) h).hasSum).congr_fun
    (fun m => mode_mass t m.val)

theorem total_mass (hn : 0 < n) (ht : 0 < t) :
    (∑ i : Fin n, (Weyl.sector t (0:Vec n) i.val).re) =
    n.factorial * density t (1:SU n) := by
  have hz : Coordinates (1:SU n).val 0 :=
    ⟨by simp,1,by change (1:Mat n) * 1 = 1 * point 0; rw [point_zero]⟩
  have hp : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have he := density_spec hn ht 1 hz
  unfold Weyl.kernel at he
  have he' := congrArg Complex.re ((div_eq_iff hp).mp he)
  simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.natCast_re,
    Complex.ofReal_im,Complex.natCast_im,zero_mul,sub_zero,mul_comm] using he'

theorem part_mass (hn : 0 < n) (ht : 0 < t) (ht' : t ≤ 1)
    {B : ℝ} (hb : gauge M * n ≤ B) (h : ℤ) {C : ℝ}
    (hc : MatrixHeat.factor n h t 1 B * factorials n ≤ C) :
    ‖part hn h (t,M)‖ ≤ C * (Weyl.sector (t/2) (0:Vec n) h).re := by
  have hh := (sector_mass (n := n) (half_pos ht) h).mul_left C
  have hp : 0 ≤ MatrixHeat.factor n h t 1 B := by unfold MatrixHeat.factor; positivity
  refine (norm_tsum_le_tsum_norm (term_summable hn ((t:ℂ),M) ht h).norm).trans ?_
  rw [← hh.tsum_eq]
  refine (term_summable hn ((t:ℂ),M) ht h).norm.tsum_le_tsum (fun m => ?_) hh.summable
  have hw := term_bound hn m.val ((t:ℂ),M) ht le_rfl ht' hb
  rw [m.property] at hw
  refine (hw.trans (mul_le_mul_of_nonneg_left (weight_bound (t/2) m.val) hp)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

end
end HeatKernel.FirstFoot.AnalyticMix
