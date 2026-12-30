/-
Rotate the three coordinate vectors in mutually orthogonal two-planes.
-/
import PolarHeat.GrassmannOrientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {i j : Three} {x y : Three → ℝ}

def front (i : Three) : Nine := ⟨i.val,by omega⟩
def back (i : Three) : Nine := ⟨i.val+3,by omega⟩

theorem apart (i j : Three) : front i ≠ back j := by
  intro h
  have he : i.val = j.val+3 := congrArg (fun x : Nine => x.val) h
  have hi : i.val < 3 := i.isLt
  omega

theorem front_inj : Function.Injective front := fun _ _ h => Fin.ext (congrArg (fun x : Nine => x.val) h)
theorem back_inj : Function.Injective back := fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg (fun x : Nine => x.val) h))

def axes (x : Three → ℝ) : Frame := of fun a i =>
  (if a = front i then cos (π*x i) else 0) + (if a = back i then sin (π*x i) else 0)

theorem overlap (x y : Three → ℝ) :
    (axes x)ᵀ * axes y = diagonal (fun i => cos (π*(x i - y i))) := by
  ext i j
  have hh : ((axes x)ᵀ * axes y) i j =
      cos (π*x i) * axes y (front i) j + sin (π*x i) * axes y (back i) j := by
    simp only [Matrix.mul_apply,transpose_apply,axes,of_apply,add_mul (ite _ _ _) (ite _ _ _),
      Finset.sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  rw [hh]
  simp only [axes,of_apply,diagonal_apply,front_inj.eq_iff,back_inj.eq_iff,
    if_neg (apart i j),if_neg (apart j i).symm]
  by_cases e : i = j
  · subst j; simp [mul_sub,Real.cos_sub]
  simp [e]

theorem axes_stiefel (x : Three → ℝ) : Stiefel (axes x) := by
  unfold Stiefel
  rw [overlap]
  simp

end
end PolarHeat.Grassmann
