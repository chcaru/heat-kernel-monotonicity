/-
The entire normalized product of an arbitrary row with summable tails.
-/
import FirstFoot.RayProduct

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {U : ℤ → ℝ} {f : ℤ → ℝ} {c : ℝ}

theorem rapid_D (hf : Rapid f) : Rapid (D f) := by
  intro x
  refine Summable.of_norm_bounded (((hf (x-1)).abs).add ((hf (x+1)).abs)) fun k => ?_
  simp only [stretch,D,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  rw [mul_sub,mul_add,mul_one,sub_eq_add_neg,exp_add,exp_add,← add_mul,← mul_add,
    ← mul_assoc]
  have he : |(k:ℝ)| ≤ exp (-(k:ℝ)) + exp k := by
    rw [abs_le]
    constructor <;> linarith [add_one_le_exp (k:ℝ),add_one_le_exp (-(k:ℝ)),
      exp_pos (k:ℝ),exp_pos (-(k:ℝ))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (exp_pos _).le) (abs_nonneg _)

theorem entire (hf : Rapid f) (c : ℝ) : Differentiable ℂ (series c f) :=
  fun z => (differentiated hf (rapid_D hf) c z).differentiableAt

/-- A normalized canonical product and its positive real values. -/
def canon (h : Tails U) (c : ℝ) := series c (h.law c).mass
def radial (h : Tails U) (c x : ℝ) := (h.law c).mass 0 / (h.law x).mass 0

variable (h : Tails U)

theorem radial_pos (c x : ℝ) : 0 < radial h c x :=
  div_pos (h.active c).mass_zero (h.active x).mass_zero

theorem law_scale (c x : ℝ) :
    stretch (x-c) (h.law c).mass = radial h c x • (h.law x).mass := by
  funext k
  rw [Pi.smul_apply,smul_eq_mul,radial,div_mul_eq_mul_div]
  apply (eq_div_iff (show (h.law x).mass 0 ≠ 0 from (h.active x).mass_zero.ne')).mpr
  exact (h.swap x c).ratio k

theorem law_rapid (c : ℝ) : Rapid (h.law c).mass := by
  intro x
  have he := law_scale h c (x+c)
  rw [add_sub_cancel_right] at he
  rw [he]
  exact (h.law (x+c)).probability.summable.mul_left _

theorem canon_eval (c x t : ℝ) :
    canon h c (pt x t) = (radial h c x : ℂ) * fourier (h.law x).mass t := by
  rw [canon,expand,law_scale,fourier_scale]

theorem canon_real (c x : ℝ) : canon h c x = (radial h c x : ℂ) := by
  simpa only [Contour.base,zero_angle,mul_one] using canon_eval h c x 0

theorem canon_entire (c : ℝ) : Differentiable ℂ (canon h c) :=
  entire (law_rapid h c) c

theorem canon_im (c x : ℝ) : (canon h c (pt x π)).im = 0 :=
  real_edges (law_rapid h c) _ (.inr (im _ _))

theorem canon_pos {x : ℝ} (hs : StrictMono U) (ha : U 0 < x) (hb : x < U 1) (c : ℝ) :
    0 < (canon h c (pt x π)).re := by
  have he : Beside U x := ⟨hs,ha,hb.trans (hs (by decide : (1:ℤ)<2)),hb.ne⟩
  obtain ⟨r,hr⟩ := he.faces h
  rw [canon_eval,Complex.mul_re,(transform _ _).1,hr.re]
  simpa [landing,hb] using mul_pos (radial_pos h c x) hr.pos

end Sampling

end
end HeatKernel.FirstFoot
