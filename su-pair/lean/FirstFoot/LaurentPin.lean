/-
One factor in the coefficient formula for the pinned tail.
-/
import FirstFoot.LaurentCut
import FirstFoot.LaurentBalance

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

variable {X Y B : ℤ → ℝ} {n : ℕ} {T c : ℝ}

theorem shift_tilt (X Y : ℤ → ℝ) (i j : ℤ) :
    tiltTerm X (Y j) i = vacancy Y (X i) j - (1-stepOne i) := by
  rw [tiltTerm,logistic,vacancy,stepOne]
  split_ifs <;> first | omega | ring

theorem product_root (X Y : ℤ → ℝ) (c : ℝ) (i j : ℤ) :
    vacancy Y (X i) j * (root X c i + exp (c-Y j)) = root X c i := by
  have h : exp (c-Y j) = root X c i * exp (X i-Y j) := by
    rw [root,← exp_add,sub_add_sub_cancel]
  rw [h,vacancy]
  field_simp

theorem shifted_factor (hr : OrderedLift n T X) (hi : Inside X c) (hb : Summable B)
    (Y : ℤ → ℝ) (i j : ℤ) :
    (fun k => conv (tail X c i) B k + tiltTerm X (Y j) i * B k) =
      linear (exp (c-Y j)) (fun k =>
        vacancy Y (X i) j * (conv (tail X c i) B k + stepOne i * B k)) := by
  funext k
  rw [linear,conv_comm (tail X c i) B,convolve_step hb hr hi,shift_tilt]
  linear_combination -(conv B (tail X c i) (k-1) + stepOne i * B (k-1)) *
    product_root X Y c i j

theorem shifted_test (hr : OrderedLift n T X) (hi : Inside X c) (hb : Summable B)
    (hz : B 0 = 0) (Y : ℤ → ℝ) (i j : ℤ) :
    weight X c B i * vacancy Y (X i) j =
      -(extract (exp (c-Y j)) (conv (tail X c i) B) +
        tiltTerm X (Y j) i * extract (exp (c-Y j)) B) := by
  have hy := exp_pos (c-Y j)
  have hf := conv_summable (tail_sum hr hi i) hb
  have hs := (hf.add (hb.mul_left (stepOne i))).mul_left (vacancy Y (X i) j)
  have he := extract_linear hy hs
  rw [← shifted_factor hr hi hb Y i j,hz,mul_zero,add_zero] at he
  have ha := ((extract_sum hy hf).add ((extract_sum hy hb).mul_left (tiltTerm X (Y j) i)))
  have hu : extract (exp (c-Y j)) (fun k => conv (tail X c i) B k +
      tiltTerm X (Y j) i * B k) = _ :=
    (extract_sum hy (hf.add (hb.mul_left (tiltTerm X (Y j) i)))).unique
      (ha.congr_fun (fun k => by ring))
  rw [← hu,he,weight,ct]
  ring
end Laurent

end
end HeatKernel.FirstFoot
