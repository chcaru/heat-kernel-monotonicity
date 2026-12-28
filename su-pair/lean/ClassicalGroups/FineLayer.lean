/-
First-order bounds on the unit window for the edge maximization problem.
-/
import ClassicalGroups.MovingFoot

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}

def unit (m : ℕ) : ℝ := 1/m

structure Fine (m : ℕ) (T z C : ℝ) : Prop extends Data m T z 1 C where
  limit : (C+10000)*unit m ≤ 1/100

namespace Fine
variable (W : Fine m T z C)
include W
theorem cost : 1 ≤ C := W.posC

theorem u_pos : 0 < unit m := by
  have := W.rank
  unfold unit
  positivity

theorem u_small : unit m ≤ 1/10000 := by
  linarith [W.limit,W.u_pos,mul_le_mul_of_nonneg_right W.posC W.u_pos.le]

theorem u_delta : unit m ≤ 24 * delta m z := delta_lower W.toScale

theorem r_pos : 0 < (C+10000)*unit m := by
  have := W.cost
  have := W.u_pos
  positivity

theorem Ct : C*unit m ≤ (1:ℝ)/100 :=
  by linarith only [W.limit,W.u_pos]

theorem Cdt : C*delta m z*unit m ≤ C*unit m :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith [W.cost]) W.uniform) W.u_pos.le

omit W in
theorem scale (x : ℝ) : x/m = x*unit m := by unfold unit;ring

theorem qq (hw : w ∈ Set.Icc (0:ℝ) 1) :
    |hessian m T w+curvature z| ≤ (C+156)*unit m := by
  have hd := W.Q hw
  rw [approx,scale,scale,abs_le] at hd
  have ⟨hl,hu⟩ := amp_bounds W.toScale
  rw [abs_le]
  constructor <;> linarith only [hd.1,hd.2,W.Cdt,W.u_pos,
    mul_le_mul_of_nonneg_right hl W.u_pos.le,mul_le_mul_of_nonneg_right hu W.u_pos.le]

theorem vv (hw : w ∈ Set.Icc (0:ℝ) 1) :
    |gradient m T w+curvature z*w| ≤ (C+156)*unit m*w := by
  simpa only [scale] using width_estimate W.toData hw

theorem strict_q (hw : w ∈ Set.Icc (0:ℝ) 1) :
    -13 ≤ hessian m T w ∧ hessian m T w ≤ -(1/4) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (W.qq hw)
  obtain ⟨hc,hd⟩ := curv_bounds W.toScale
  constructor <;> linarith [W.limit,W.u_pos]

theorem strict_v (hw : w ∈ Set.Icc (0:ℝ) 1) :
    -13*w ≤ gradient m T w ∧ gradient m T w ≤ -(1/4)*w := by
  obtain ⟨hl,hu⟩ := abs_le.mp (W.vv hw)
  obtain ⟨hc,hd⟩ := curv_bounds W.toScale
  constructor <;> linarith only [hl,hu,mul_le_mul_of_nonneg_right hc hw.1,
    mul_le_mul_of_nonneg_right hd hw.1,mul_le_mul_of_nonneg_right W.limit hw.1,
    mul_nonneg W.u_pos.le hw.1,hw.1]

theorem bound_q (hw : w ∈ Set.Icc (0:ℝ) 1) : |hessian m T w| ≤ 13 := by
  rw [abs_le]
  constructor <;> linarith [(W.strict_q hw).1,(W.strict_q hw).2]

theorem bound_v (hw : w ∈ Set.Icc (0:ℝ) 1) : |gradient m T w| ≤ 13 := by
  rw [abs_le]
  constructor <;> linarith [(W.strict_v hw).1,(W.strict_v hw).2,hw.1,hw.2]

end Fine
end
end HeatKernel.FirstFoot.Layer
