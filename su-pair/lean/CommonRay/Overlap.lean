/-
Split the time and move the two spatial derivatives to different
factors. The formula holds on singular strata as well as regular ones.
-/
import CommonRay.Mixture

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory
variable {X : Mat n} {s t r : ℝ}

theorem speed_cont (hn : 0 < n) (ht : 0 < t) (X : Mat n) :
    Continuous (velocity hn X t) :=
  Complex.continuous_re.comp ((diff_cont (extend hn ht).smooth X).comp continuous_subtype_val)

theorem correlation (hn : 0 < n) (ht : 0 < t) (hX : Tangent X) (g : SU n) (s r : ℝ) :
    (∫ x, density t (x * ray X hX.path s) * density t (g*x * ray X hX.path r) ∂haar hn) =
      density (t+t) (g * ray X hX.path (r-s)) := by
  let E := ray X hX.path
  have he := overlap hn ht ht (E s) (E r * g)
  have hv : (∫ x, density t (x * E s) * density t (g*x * E r) ∂haar hn) =
      ∫ x, density t (E s*x) * density t (E r * g*x) ∂haar hn := by
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    dsimp only
    rw [cyclic hn ht x,cyclic hn ht (g*x),mul_assoc]
  refine hv.trans (he.trans ?_)
  rw [sub_eq_add_neg,ray_product,ray_neg,mul_assoc,
    cyclic hn (add_pos ht ht) (E r),mul_assoc]
  change density (t+t) (g * ((E s)⁻¹ * E r)) = _
  rw [← ray_neg,← ray_product,add_comm (-s) r,ray_product,ray_neg]

theorem shifted_first (hn : 0 < n) (ht : 0 < t) (hX : Tangent X) (g : SU n) (r : ℝ) :
    (∫ x, velocity hn X t x * density t (g*x * ray X hX.path r) ∂haar hn) =
      -velocity hn X (t+t) (g * ray X hX.path r) := by
  let E := ray X hX.path
  let F := fun x : SU n => density t (g*x * E r)
  have hf : Continuous F := (density_cont hn ht).comp
    ((continuous_const.mul continuous_id).mul continuous_const)
  have hu : Continuous (fun p : ℝ × SU n => p.2 * E p.1) :=
    continuous_snd.mul ((ray_cont _).comp continuous_fst)
  have hd := haar_deriv hn (f := fun s x => density t (x * E s) * F x)
    (g := fun s x => velocity hn X t (x * E s) * F x) (neg_one_lt_zero) zero_lt_one
    (fun s _ => ((density_cont hn ht).comp (continuous_id.mul continuous_const)).mul hf)
    (((speed_cont hn ht X).comp hu).mul (hf.comp continuous_snd)).continuousOn
    (fun s _ x => (first hn ht hX x s).mul_const _)
  have hk := (first hn (add_pos ht ht) hX g (r-0)).comp 0 ((hasDerivAt_id' 0).const_sub r)
  simp only [E,F,correlation hn ht hX,ray_start,mul_one] at hd
  simp only [Function.comp_def,sub_zero,mul_one,mul_neg] at hk
  exact hd.unique hk

theorem shifted_second (hn : 0 < n) (ht : 0 < t) (hX : Tangent X) (g : SU n) :
    (∫ x, velocity hn X t x * velocity hn X t (g*x) ∂haar hn) = -bending hn X (t+t) g := by
  let E := ray X hX.path
  have hu : Continuous (fun p : ℝ × SU n => g*p.2 * E p.1) :=
    (continuous_const.mul continuous_snd).mul ((ray_cont _).comp continuous_fst)
  have hf := speed_cont hn ht X
  have hd := haar_deriv hn (f := fun s x => velocity hn X t x * density t (g*x * E s))
    (g := fun s x => velocity hn X t x * velocity hn X t (g*x * E s))
    neg_one_lt_zero zero_lt_one
    (fun s _ => hf.mul ((density_cont hn ht).comp
      ((continuous_const.mul continuous_id).mul continuous_const)))
    ((hf.comp continuous_snd).mul (hf.comp hu)).continuousOn
    (fun s _ x => (first hn ht hX (g*x) s).const_mul _)
  have hk := (second hn (add_pos ht ht) hX g 0).neg
  simp only [E,shifted_first hn ht hX,ray_start,mul_one] at hd
  simp only [ray_start,mul_one] at hk
  exact hd.unique hk

end
end HeatKernel.FirstFoot.CommonRay
