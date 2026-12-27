/-
Directional derivatives of periodic functions. The inverse Gram
matrix in determinant-one coordinates subtracts one n-th of the
second derivative along the all-ones vector.
-/
import FirstFoot.TorusTranslate

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Torus
noncomputable section

open MeasureTheory Weyl
open Gaussian Wronskians Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

variable {f : Vec n → ℂ}

def direction (v : Vec n) (f : Vec n → ℂ) (x : Vec n) := fderiv ℝ f x v

def second (v : Vec n) (f : Vec n → ℂ) := direction v (direction v f)

def unit (i : Fin n) : Vec n := Pi.single i 1

def radial (f : Vec n → ℂ) (x : Vec n) :=
  ((∑ i : Fin n, second (unit i) f x) - second 1 f x / n) / (4 * (π:ℂ)^2)
    + (rhoSq n:ℂ) * f x

theorem direction_cont (hf : ContDiff ℝ 1 f) (v : Vec n) : Continuous (direction v f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem direction_smooth (hf : ContDiff ℝ 2 f) (v : Vec n) : ContDiff ℝ 1 (direction v f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem second_cont (hf : ContDiff ℝ 2 f) (v : Vec n) : Continuous (second v f) :=
  direction_cont (direction_smooth hf v) v

theorem radial_cont (hf : ContDiff ℝ 2 f) : Continuous (radial f) := by
  exact (((continuous_finsetSum _ fun i _ => second_cont hf (unit i)).sub
    ((second_cont hf 1).div_const _)).div_const _).add (continuous_const.mul hf.continuous)

theorem along (hf : ContDiff ℝ 1 f) (v x : Vec n) (r : ℝ) :
    HasDerivAt (fun s : ℝ => f (s • v + x)) (direction v f (r • v + x)) r := by
  have he : HasDerivAt (fun s : ℝ => s • v + x) v r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const v).add_const x
  exact (hf.differentiable_one _).hasFDerivAt.comp_hasDerivAt r he

theorem direction_periodic (hf : ContDiff ℝ 1 f) (hp : Periodic f) (v : Vec n) :
    Periodic (direction v f) := by
  intro k x
  have h1 := along hf v (integerMap n k + x) 0
  have h2 := along hf v x 0
  have he : (fun s : ℝ => f (s • v + (integerMap n k + x))) = fun s : ℝ => f (s • v + x) := by
    funext s
    rw [add_left_comm,hp k]
  rw [he] at h1
  simpa only [zero_smul,zero_add] using h1.unique h2

end
end HeatKernel.FirstFoot.Torus
