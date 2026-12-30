/-
The overlap of two gauges of one oriented plane is the unique special orthogonal change of basis.
-/
import PolarHeat.GrassmannAngles

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {i j : Three} {x y : Three → ℝ}

theorem change_of_basis {A B : Frame} (h : Stiefel A) (e : Same A B) :
    Aᵀ * B ∈ specialOrthogonalGroup Three ℝ := by
  obtain ⟨C,hc,rfl⟩ := e
  rwa [← Matrix.mul_assoc,h,Matrix.one_mul]

def aligned (x y : Three → ℝ) : Prop := ∀ i, sin (π*(x i - y i)) = 0

theorem align_iff :
    (axes x)ᵀ * axes y ∈ orthogonalGroup Three ℝ ↔ aligned x y := by
  rw [mem_orthogonalGroup_iff,overlap,diagonal_transpose,diagonal_mul_diagonal]
  constructor
  · intro h i
    have e := congrArg (fun D : Matrix Three Three ℝ => D i i) h
    simp only [diagonal_apply_eq,one_apply_eq] at e
    nlinarith [sin_sq_add_cos_sq (π*(x i-y i))]
  · intro h
    ext i j
    rw [diagonal_apply,one_apply]
    split_ifs
    · nlinarith [sin_sq_add_cos_sq (π*(x i-y i)),h i]
    · rfl

theorem align_recover (h : aligned x y) :
    axes x * ((axes x)ᵀ * axes y) = axes y := by
  rw [overlap]
  ext a i
  rw [mul_diagonal]
  have he : π*x i - π*(x i-y i) = π*y i := by ring
  have hc := congrArg cos he
  have hs := congrArg sin he
  rw [cos_sub,h i,mul_zero,add_zero] at hc
  rw [sin_sub,h i,mul_zero,sub_zero] at hs
  simp only [axes,of_apply,add_mul,ite_mul,zero_mul,hc,hs]

end
end PolarHeat.Grassmann
