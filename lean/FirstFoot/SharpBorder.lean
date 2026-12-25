/-
The common minors with a varying first row, for values and turn derivatives.
-/
import FirstFoot.SharpTrace

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

variable {v c a : ℝ} {d : ℕ} {f : ℝ → ℝ}

theorem of_fast (h : Fast (fun t => exp (c*t)*(f t-a)) 0) : Next c d f a 0 := by
  induction d with
  | zero => simpa only [Next,scale,pow_zero,mul_one] using h.limit
  | succ d ih => exact ih.up

def border (m : ℕ) (v : ℝ) (Z : ℕ → ℝ → ℝ) (t : ℝ) :=
  ∑ j : Fin (m+1), (-1:ℝ)^j.val * Z (consecutive (m+1) j) t *
    minorAt (consecutive (m+1) ∘ j.succAbove) (common m m) t (v*t)

def size (d : ℕ) := (2:ℝ)^d * Terminal.profile (consecutive d)

theorem size_pos (d : ℕ) : 0 < size d := mul_pos (by positivity) (profile_pos d)

theorem border_next (d : ℕ) (hv : 1/2 ≤ v) (hv' : v < 1) {Z : ℕ → ℝ → ℝ} {g : ℕ → ℝ}
    (h : ∀ k, Next (1-v) d (Z k) (g k) 0) :
    Next (1-v) d (border (d+1) v Z)
      (g (d+1)*Terminal.profile (consecutive (d+1))) (size d*(g d-g (d+1))) := by
  let w := consecutive (d+2)
  have he := Next.sum univ fun j : Fin (d+2) =>
    ((h (w j)).smul ((-1:ℝ)^j.val)).mul
      (common_next (d+1) hv hv' (w ∘ j.succAbove)) (sub_pos.mpr hv')
  simp only [w,mul_zero,zero_mul,zero_add,head_value,wave_amplitude] at he
  convert he using 1
  · rfl
  rw [size,show (2:ℝ)^d * Terminal.profile (consecutive d) * (g d - g (d+1)) =
      -(2:ℝ)^d * ((g (d+1) - g d) * Terminal.profile (consecutive d)) by ring,
    ← head_next,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def piece (m : ℕ) (y v : ℝ) (r k : ℕ) (t : ℝ) :=
  exp (t*cost v y)*pureColumn m y t (v*t) r k

def value (m : ℕ) (y v t : ℝ) :=
  exp (t*cost v y)*Mixed.stripped m m y t (v*t) 0

def tangent (m : ℕ) (y v t : ℝ) :=
  exp (t*cost v y)*Mixed.stripped m m y t (v*t) 1 + 2*t*y*value m y v t

theorem piece_eq (m : ℕ) (y v t : ℝ) (r : ℕ) :
    exp (t*cost v y)*Mixed.stripped m m y t (v*t) r = border m v (piece m y v r) t := by
  rw [Mixed.stripped,det,Matrix.det_succ_row_zero,mul_sum,border]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply,first,Function.comp_apply]
  change exp _ * (_ * _ * minorAt (consecutive (m+1) ∘ j.succAbove)
    (common m m) t (v*t)) = _
  unfold piece
  ring

def gradient (y : ℝ) (k : ℕ) := (k:ℝ)*y^(k-1)

def marked (m : ℕ) (y v : ℝ) (k : ℕ) (t : ℝ) :=
  piece m y v 1 k t + 2*t*y*piece m y v 0 k t

theorem tangent_eq (m : ℕ) (y v : ℝ) :
    tangent m y v = border m v (marked m y v) := by
  funext t
  rw [tangent,value,piece_eq,piece_eq,border,border,border,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold marked; ring

end Sharp

end
end HeatKernel.FirstFoot
