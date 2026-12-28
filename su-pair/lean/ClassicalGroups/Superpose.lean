/-
Constant linear combinations and changes of the time origin.
-/
import ClassicalGroups.Caloric

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

def remove (F G : Scalar) (a : ℝ) : Scalar := fun t x y => F t x y - a * G t x y

def start (h : ℝ) (F : Scalar) : Scalar := fun t => F (h + max t 0)

theorem second_sub {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (a x : ℝ) :
    deriv (deriv (fun s => f s - a*g s)) x =
      deriv (deriv f) x - a * deriv (deriv g) x := by
  have he : deriv (fun s => f s - a*g s) = fun s => deriv f s - a * deriv g s :=
    funext fun s => (((hf.differentiable (by norm_num) s).hasDerivAt).fun_sub
      ((hg.differentiable (by norm_num) s).hasDerivAt.const_mul a)).deriv
  rw [he]
  have hf' := ((hf.of_le (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).deriv' (n:=1)).differentiable one_ne_zero
  have hg' := ((hg.of_le (show (1:ℕ∞ω)+1 ≤ 2 by norm_num)).deriv' (n:=1)).differentiable one_ne_zero
  exact ((hf' x).hasDerivAt.fun_sub ((hg' x).hasDerivAt.const_mul a)).deriv

theorem Caloric.sub (hf : Caloric F) (hg : Caloric G) (a : ℝ) : Caloric (remove F G a) := by
  refine ⟨fun t ht y => (hf.horiz t ht y).sub (contDiff_const.mul (hg.horiz t ht y)),
    fun t ht x => (hf.vert t ht x).sub (contDiff_const.mul (hg.vert t ht x)),
    fun t ht x y => ?_⟩
  apply ((hf.heat t ht x y).fun_sub ((hg.heat t ht x y).const_mul a)).congr_deriv
  unfold diffusion dx dy remove
  rw [second_sub (hf.horiz t ht y) (hg.horiz t ht y),second_sub (hf.vert t ht x) (hg.vert t ht x)]
  ring

theorem sub_x (hf : Caloric F) (hg : Caloric G) (a : ℝ) (ht : 0 < t) :
    dx (remove F G a) t = remove (dx F) (dx G) a t :=
  funext fun x => funext fun y =>
    ((hf.dx_at ht x y).fun_sub ((hg.dx_at ht x y).const_mul a)).deriv

theorem sub_y (hf : Caloric F) (hg : Caloric G) (a : ℝ) (ht : 0 < t) :
    dy (remove F G a) t = remove (dy F) (dy G) a t :=
  funext fun x => funext fun y =>
    ((hf.dy_at ht x y).fun_sub ((hg.dy_at ht x y).const_mul a)).deriv

theorem Free.sub (hf : Free F) (hg : Free G) (a : ℝ) : Free (remove F G a) :=
  ⟨hf.value.sub hg.value a,
   (hf.first.sub hg.first a).transfer fun _ ht => (sub_x hf.value hg.value a ht).symm,
   (hf.second.sub hg.second a).transfer fun _ ht => (sub_y hf.value hg.value a ht).symm⟩

theorem Caloric.later (hf : Caloric F) (ha : 0 < a) : Caloric (start a F) := by
  refine ⟨fun _ _ y => hf.horiz _ (by positivity) y,
    fun _ _ x => hf.vert _ (by positivity) x,fun t ht x y => ?_⟩
  rw [show diffusion (start a F) t x y = diffusion F (a+t) x y by
    unfold diffusion dx dy start; rw [max_eq_left ht.le]]
  have h := (hf.heat (a+t) (by positivity) x y).comp t ((hasDerivAt_id' t).const_add a)
  rw [mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  simp [start,max_eq_left hs.le]

theorem Free.later (hf : Free F) (ha : 0 < a) : Free (start a F) :=
  ⟨hf.value.later ha,hf.first.later ha,hf.second.later ha⟩
end
end HeatKernel.FirstFoot.Triangle
