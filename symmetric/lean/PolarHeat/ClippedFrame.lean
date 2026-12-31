/-
Projection to the positive orthant in the orthonormal frame preserves tangency on each simplex wall, including unequal intercepts.
-/
import PolarHeat.PositiveCurrent
import PolarHeat.SimplexCoordinates

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Ordered Stratum
variable {k : ℕ} {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {c : Coordinates k V}

def clip (c : Coordinates k V) (f : V → ℝ) (x : V) : V :=
  ∑ i, plus (D (c.axis i) f) x • c.axis i

theorem axis_clip (c : Coordinates k V) (f : V → ℝ) (x : V) (i) :
    ⟪c.axis i,clip c f x⟫ = max 0 (fderiv ℝ f x (c.axis i)) := by
  rw [clip,inner_sum,sum_eq_single i]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,c.basis.norm_eq_one,one_pow,mul_one]
    rfl
  · intro j _ hj
    rw [real_inner_smul_right,c.basis.inner_eq_zero hj.symm,mul_zero]
  simp

theorem axes_clip (c : Coordinates k V) (f : V → ℝ) (x : V) (i) :
    ⟪c.axes i,clip c f x⟫ = max 0 (fderiv ℝ f x (c.axes i)) := by
  rw [Coordinates.axes,real_inner_smul_left,axis_clip,mul_max_of_nonneg _ _ (c.side_pos i).le,
    mul_zero,map_smul,smul_eq_mul]

lemma clip_wall (hw : w ∈ panels c.axes) (h : fderiv ℝ f x w.n = 0) :
    ⟪w.n,clip c f x⟫ = 0 := by
  rcases panels_normal w hw with ⟨i,hh|hh⟩|⟨i,j,_,hh⟩
  · rw [hh] at h;rw [hh,axes_clip,h,max_self]
  · rw [hh,map_neg,neg_eq_zero] at h
    rw [hh,inner_neg_left,axes_clip,h,max_self,neg_zero]
  rw [hh,map_sub,sub_eq_zero] at h
  rw [hh,inner_sub_left,axes_clip,axes_clip,h,sub_self]

end
end PolarHeat.Chamber
