/-
The product rule for the conjugated angular Laplacian in the
coordinate frame with inverse Gram matrix I - 11ᵀ/n.
-/
import FirstFoot.GeometricPlane

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

variable {f g : Vec n → ℂ}

def lap (f : Vec n → ℂ) (x : Vec n) :=
  ((∑ i : Fin n, second (unit i) f x) - second 1 f x / n) / (4 * (π:ℂ)^2)

def cross (f g : Vec n → ℂ) (x : Vec n) :=
  ((∑ i : Fin n, direction (unit i) f x * direction (unit i) g x)
    - direction 1 f x * direction 1 g x / n) / (2 * (π:ℂ)^2)

theorem direction_mul (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (v x : Vec n) :
    direction v (fun y => f y * g y) x =
      direction v f x * g x + f x * direction v g x := by
  have he := (along hf v x 0).mul (along hg v x 0)
  simpa only [zero_smul,zero_add] using (along (hf.mul hg) v x 0).unique he

theorem second_product (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (v x : Vec n) :
    second v (fun y => f y * g y) x = second v f x * g x +
      f x * second v g x + 2 * (direction v f x * direction v g x) := by
  have hf' := hf.of_le (by norm_num : 1 ≤ (2 : WithTop ℕ∞))
  have hg' := hg.of_le (by norm_num : 1 ≤ (2 : WithTop ℕ∞))
  have ha := direction_smooth hf v
  have hb := direction_smooth hg v
  have he := ((along ha v x 0).mul (along hg' v x 0)).fun_add
    ((along hf' v x 0).mul (along hb v x 0))
  have hd := along (direction_smooth (hf.mul hg) v) v x 0
  simp only [zero_smul,zero_add,direction_mul hf' hg'] at hd
  have hh := hd.unique he
  simp only [zero_smul,zero_add] at hh
  rw [second,hh,second,second]
  ring

theorem radial_product (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Vec n) :
    radial (fun y => f y * g y) x =
      lap f x * g x + f x * radial g x + cross f g x := by
  simp only [radial,lap,cross,second_product hf hg,sum_add_distrib,← sum_mul,← mul_sum]
  ring

end
end HeatKernel.FirstFoot.Geometric
