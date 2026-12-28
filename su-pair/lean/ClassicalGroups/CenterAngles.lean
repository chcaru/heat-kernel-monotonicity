/-
Subtracting the mean and multiplying by the first central element.
-/
import ClassicalGroups.BlockFourth

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


def center (x : Vec n) : Vec n := x - ((∑ i, x i)/n) • (1:Vec n)

theorem center_add (x y : Vec n) : center (x+y) = center x + center y := by
  simp only [center,Pi.add_apply,sum_add_distrib,add_div,add_smul]
  abel

theorem center_mul (r : ℝ) (x : Vec n) : center (r • x) = r • center x := by
  simp [center,← mul_sum,smul_sub,mul_div_assoc,smul_smul]

theorem center_fix {x : Vec n} (h : ∑ i, x i = 0) : center x = x := by simp [center,h]

@[simp] theorem center_zero (n : ℕ) : center (0:Vec n) = 0 := center_fix (by simp)

theorem center_const (hn : 0 < n) : center (1:Vec n) = 0 := by
  simp [center,hn.ne']

theorem center_sum (hn : 0 < n) (x : Vec n) : ∑ i, center x i = 0 := by
  simp [center,sum_sub_distrib]
  field_simp
  simp

theorem center_smooth (n : ℕ) : ContDiff ℝ ∞ (center (n := n)) := by
  unfold center;fun_prop

theorem center_perm (p : Sn n) (x : Vec n) :
    center (x ∘ p) = (center x) ∘ p := by
  funext i
  simp [center,Equiv.sum_comp]

theorem center_ei (i : Fin n) : center (ei i) = -Transitions.lift i 1 := by
  funext j
  by_cases hj : j = i <;> simp [center,ei,Transitions.lift,Lattice.move,hj]
  ring

theorem balanced_eq (i : Fin n) :
    Geometric.balanced i = (1/(2*π):ℝ) • center (ei i) := by
  simp [Geometric.balanced,center,ei,Torus.unit]

def angle (b : Fin n) (x : Vec n) := Transitions.lift b 1 + center x

theorem angle_sum (b : Fin n) (x : Vec n) : ∑ i, angle b x i = 0 := by
  simp only [angle,Pi.add_apply,sum_add_distrib,lift_sum,center_sum (Fin.pos b),add_zero]

def atPoint (b : Fin n) (x : Vec n) : SU n := ⟨point (angle b x),point_special (angle_sum _ _)⟩

theorem atPoint_val (b : Fin n) (x : Vec n) :
    (atPoint b x).val = root n 1 • point (center x) := by
  change point (Transitions.lift b 1 + center x) = _
  rw [point_add,show point (Transitions.lift b 1) = root n 1 • 1 from scalar_eq b 1,
    smul_mul_assoc,one_mul]

theorem atPoint_zero (b : Fin n) : atPoint b 0 = Transitions.scalar b 1 := by
  exact Subtype.ext (by simp [atPoint,angle,Transitions.scalar])

theorem smooth_point (n : ℕ) : ContDiff ℝ ∞ (point (n := n)) := by
  let d := LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Fin n) ℝ ℂ)
  have h : ContDiff ℝ ∞ (fun x : Vec n => phase ∘ x) := by
    apply contDiff_pi.mpr
    intro i
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)).mul contDiff_const).cexp
  exact d.contDiff.comp h
end
end HeatKernel.FirstFoot.Branches
