/-
The finite span of separated waves is stable under both partial
derivatives and reflection. Its evolution is the flat heat equation.
-/
import SmallRanks.Plane

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {f g : Scalar}

theorem Flat.scale (hf : Flat f) (r : ℝ) : Flat (fun t x y => r * f t x y) := by
  induction hf with
  | zero => simp only [mul_zero]; exact .zero
  | tone c u v =>
    simpa only [SmallRanks.tone,mul_assoc,Complex.re_ofReal_mul] using
      Flat.tone (r*c) u v
  | add _ _ ih ig => simp only [mul_add]; exact ih.add ig

theorem Flat.subMultiple (hf : Flat f) (hg : Flat g) (r : ℝ) :
    Flat (fun t x y => f t x y - r * g t x y) := by
  simpa only [neg_mul,sub_eq_add_neg] using hf.add (hg.scale (-r))

theorem Flat.sum {ι : Type} (s : Finset ι) (F : ι → Scalar) (h : ∀ i, Flat (F i)) :
    Flat (fun t x y => ∑ i ∈ s, F i t x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .zero
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem Flat.even (hf : Flat f) : Flat (fun t x y => f t x (-y)) := by
  induction hf with
  | zero => exact .zero
  | tone c u v =>
    simpa only [SmallRanks.tone,freq,neg_sq,Complex.ofReal_neg,neg_mul,mul_neg] using
      Flat.tone c u (-v)
  | add _ _ ih ig => exact ih.add ig

def diffusion (f : Scalar) : Scalar :=
  fun t x y => dx (dx f) t x y / 2 + dy (dy f) t x y / 6

theorem tone_twice (c : ℂ) (u v t x y w : ℝ) :
    (tone (c * (Complex.I*w) * (Complex.I*w)) u v t x y).re =
      -w^2 * (tone c u v t x y).re := by
  have he : c * (Complex.I*w) * (Complex.I*w) = ((-w^2:ℝ):ℂ) * c := by
    push_cast
    linear_combination c*(w:ℂ)^2*Complex.I_sq
  rw [he,tone,tone,mul_assoc,Complex.re_ofReal_mul]

theorem Flat.heat (hf : Flat f) (t x y : ℝ) :
    HasDerivAt (fun s => f s x y) (diffusion f t x y) t := by
  induction hf with
  | zero =>
    refine (hasDerivAt_const t (0:ℝ)).congr_deriv ?_
    unfold diffusion SmallRanks.dx SmallRanks.dy
    simp
  | tone c u v =>
    apply (re_deriv (tone_t c u v t x y)).congr_deriv
    simp only [diffusion,dx_tone,dy_tone,tone_twice,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,freq]
    ring
  | add hf hg ih ig =>
    apply (ih.fun_add ig).congr_deriv
    rw [diffusion,diffusion,diffusion,dx_add hf hg,dx_add hf.dx hg.dx,
      dy_add hf hg,dy_add hf.dy hg.dy]
    ring

end
end HeatKernel.FirstFoot.SmallRanks
