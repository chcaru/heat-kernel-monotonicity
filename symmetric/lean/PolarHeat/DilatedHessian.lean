/-
Compute the weighted diagonal Hessian after contraction about the face.
-/
import PolarHeat.WallMoment
import PolarHeat.WallGerm
import PolarHeat.SmoothLaplacian

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

def dilated (f : V → ℝ) (x : V) (r : ℝ) (z : V) := f (x + r • z)

lemma dilated_smooth (hf : ContDiff ℝ ∞ f) (x : V) (r : ℝ) : ContDiff ℝ ∞ (dilated f x r) :=
  hf.comp (contDiff_const.add (contDiff_const.smul contDiff_id))

lemma dilated_first (hf : ContDiff ℝ ∞ f) (x y v : V) (r : ℝ) :
    fderiv ℝ (dilated f x r) y v = r * fderiv ℝ f (x+r • y) v := by
  apply (fixed_line ((dilated_smooth hf x r).differentiable (by simp) y) v).unique
  simpa only [dilated,smul_add,smul_comm r _ v,← add_assoc,map_smul,smul_eq_mul] using!
    fixed_line (hf.differentiable (by simp) (x+r • y)) (r • v)

lemma dilated_second (hf : ContDiff ℝ ∞ f) (x v : V) (r : ℝ) :
    second (dilated f x r) 0 v v = r^2 * second f x v v := by
  apply (fixed_second ((dilated_smooth hf x r).of_le (by decide)) 0 v v).unique
  simp only [dilated_first hf,zero_add,smul_comm r _ v]
  have he := (fixed_second (hf.of_le (by decide)) x (r • v) v).const_mul r
  simpa only [second,map_smul,_root_.smul_apply,smul_eq_mul,sq,mul_assoc] using! he

variable {ε : ℝ} (B : WallGerm R q ε)

lemma second_weight (hf : ContDiff ℝ ∞ f) (x v : V) (c r : ℝ) :
    second (fun y => c * B.val y * dilated f x r y) 0 v v =
    c * (r^2 * second f x v v + f x * second B.val 0 v v -
      r/ε * cross (wallVector R q) (fderiv ℝ f x) v v) := by
  have hd := dilated_smooth hf x r
  have hp : (fun y => c * B.val y * dilated f x r y) = c • (fun y => B.val y * dilated f x r y) :=
    funext fun _ => mul_assoc ..
  rw [hp,second_scalar ((B.smooth.mul hd).contDiffAt.of_le (by decide)),
    second_mul (B.smooth.of_le (by decide)) (hd.of_le (by decide)),
    B.unit,B.grad,dilated_first hf,dilated_second hf,cross_apply,smul_zero,add_zero]
  simp only [dilated,smul_zero,add_zero]
  ring
end
end PolarHeat.Stratum
