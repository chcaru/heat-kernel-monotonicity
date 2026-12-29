/-
An exact product identity at a perpendicular foot. It applies to
any individual off-cut branch and any common rescaling in time.
-/
import PolarHeat.SecondRules
import Mathlib.Analysis.InnerProductSpace.Calculus

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def bump (s : ℝ) (c x : V) := bell s (x-c)

lemma bump_grad (s : ℝ) (c x v : V) :
    fderiv ℝ (bump s c) x v = -2 * s * bump s c x * ⟪x-c,v⟫ := by
  unfold bump
  rw [(bell_deriv s c x).fderiv]
  simp only [dbell, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]

omit [FiniteDimensional ℝ V] in
lemma bump_smooth (s : ℝ) (c : V) : ContDiff ℝ 2 (bump s c) := by
  exact (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp

lemma bump_second (s : ℝ) (c x v w : V) :
    second (bump s c) x v w = -2 * s * bump s c x *
      (⟪v,w⟫ - 2 * s * ⟪x-c,v⟫ * ⟪x-c,w⟫) := by
  have he := fixed_second (bump_smooth s c) x v w
  have hd := ((fixed_line ((bump_smooth s c).differentiable (by norm_num) x) v).const_mul
    (-2 * s)).mul (Gaussian.inner_line (x-c) v w 0)
  simp only [zero_smul, add_zero, bump_grad] at hd
  refine he.unique ((hd.congr_deriv ?_).congr_of_eventuallyEq ?_)
  · ring
  exact Eventually.of_forall fun t => by simp only [bump_grad, Pi.mul_apply, add_sub_right_comm (a := x) (c := c)]

/-- Remove the Gaussian and an arbitrary common power of time.
Using a Gaussian normalized to one at the test point avoids a
special convention for the dimension factor. -/
def unweight (t : ℝ) (c p : V) (f : V → ℝ) (y : V) :=
  exp ((‖y-c‖ ^ 2 - ‖p-c‖ ^ 2) / (2*t)) * f y

lemma second_unweight {f : V → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) (c x v w : V)
    (hp : ⟪x-c,v⟫ = 0) (ho : ⟪v,w⟫ = 0) :
    second (unweight t c x f) x v w =
      second f x v w + (1/t) * ⟪x-c,w⟫ * fderiv ℝ f x v := by
  let s := -(2*t)⁻¹
  let A := bump s c x
  have ha : A ≠ 0 := (exp_pos _).ne'
  have he : unweight t c x f = fun y => A⁻¹ * (bump s c y * f y) := by
    funext y
    unfold unweight A bump bell s
    rw [← mul_assoc, ← exp_neg, ← exp_add]
    congr 2
    simp only [div_eq_mul_inv]; ring
  have hc : ContDiff ℝ 2 (fun _ : V => A⁻¹) := contDiff_const
  have hc' : second (fun _ : V => A⁻¹) x v w = 0 := by simp [second]
  rw [he, second_mul hc ((bump_smooth s c).mul hf), hc', second_mul (bump_smooth s c) hf,
    bump_second, bump_grad, bump_grad, hp, ho]
  simp [show bump s c x = A from rfl]
  rw [show 2 * s = -(1/t) by unfold s; rw [mul_inv]; ring]
  field_simp


omit [FiniteDimensional ℝ V] in
lemma grad_unweight {x : V} {f : V → ℝ} (hf : DifferentiableAt ℝ f x) (t : ℝ) (c v : V) :
    fderiv ℝ (unweight t c x f) x v = fderiv ℝ f x v + (1/t) * ⟪x-c,v⟫ * f x := by
  let g : V → ℝ := fun y => exp ((‖y-c‖ ^ 2 - ‖x-c‖ ^ 2) / (2*t))
  have hd : DifferentiableAt ℝ g x := by
    unfold g
    simp_rw [div_eq_mul_inv]
    have hr : DifferentiableAt ℝ (fun y : V => ‖y-c‖ ^ 2) x :=
      (differentiableAt_id.sub_const c).norm_sq ℝ
    exact ((hr.sub_const (‖x-c‖^2)).mul_const (2*t)⁻¹).exp
  have he : g x = 1 := by simp [g]
  have ha : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hb := ((((ha.sub_const c).norm_sq).sub_const (‖x-c‖^2)).div_const (2*t)).exp
  have hv : fderiv ℝ g x v = 1/t * ⟪x-c,v⟫ := by
    refine (fixed_line hd v).unique (hb.congr_deriv ?_)
    simp only [zero_smul, add_zero, sub_self, zero_div, exp_zero, one_mul]
    rw [div_eq_mul_inv, mul_inv]; ring
  change fderiv ℝ (fun y => g y * f y) x v = _
  rw [fixed_mul hd hf, he, hv]; ring
end
end PolarHeat
