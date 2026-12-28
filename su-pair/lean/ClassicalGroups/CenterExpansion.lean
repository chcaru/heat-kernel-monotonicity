/-
The centered moment determinant. Relabeling removes the extra monomial in the common-row convention.
-/
import ClassicalGroups.CenterRow
import FirstFoot.WeylPeriod
import FirstFoot.LatIdentify
import FirstFoot.LatCluster

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

namespace Row

variable (R : Row n T)

def scale (_ : Row n T) := (common n (n+1)).eval T 0

theorem common_ratio (x : ℝ) :
    (common n (n+1)).eval T x = R.scale * radial R.tails 0 x := by
  have h := R.root_data.radial_value x
  rw [raw_real,raw_real] at h
  simp only [bank,Nat.cast_zero,zero_mul,zero_add,one_mul,neg_zero,exp_zero] at h
  have he : radial R.tails 0 x = exp x * radial (R.root_data.row.summable_odds R.ht) 0 x := by
    simpa using! relabel_real (R.lower.1.summable_odds R.ht) 1 R.tails x
  rw [scale,he,mul_left_comm]
  rw [← h,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

theorem scale_ne : R.scale ≠ 0 := by
  have h := R.root_data.nonzero
  rw [raw_real] at h
  simpa [bank,scale] using h

theorem expanded (x : ℝ) :
    HasSum (stretch x (R.scale • R.law.mass)) (common n (n+1) |>.eval T x) := by
  rw [R.common_ratio]
  have h := law_scale R.tails 0 x
  rw [sub_zero] at h
  have hp := ((R.tails.law x).probability.mul_left (radial R.tails 0 x)).mul_left R.scale
  rw [mul_one] at hp
  refine hp.congr_fun fun k => ?_
  have hk := congrFun h k
  simp only [Pi.smul_apply,smul_eq_mul,stretch] at hk
  simp only [law,Pi.smul_apply,smul_eq_mul,stretch,mul_left_comm _ R.scale,hk]

theorem expansion :
    Lattice.Expansion (n+1) (orders (0:Vec n)) T 0 (R.scale • R.law.mass) := by
  intro x
  rw [show orders (0:Vec n) = consecutive n from orders_const 0]
  simp only [Pi.zero_apply,sum_const_zero,add_zero]
  exact R.expanded x

theorem levels :
    signed (n+1) (Weyl.levels T (0:Vec n)) = R.scale • R.law.mass := by
  have hc : Complete (orders (0:Vec n)) (0:Vec n) := by
    simpa [Int.fract] using! (Weyl.complete (0:Vec n))
  have he : Lattice.recenter (0:Vec n) 0 0 = 0 := by ext; simp [Lattice.recenter]
  have hh := Lattice.level_formula (u := (0:Vec n)) (w := 0) (b := 0) (σ := n+1)
    (a := R.scale • R.law.mass) R.ht (by simp) hc (by rw [he]; exact R.expansion)
  ext k
  simpa [Weyl.levels,reduced,Gaussian.wave] using congrFun hh.symm k

end Row
end
end HeatKernel.FirstFoot.Winding
