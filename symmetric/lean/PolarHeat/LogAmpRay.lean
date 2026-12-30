/-
Differentiate the logarithmic root product along every nonfocal ray, including on walls.
-/
import PolarHeat.JacobiField
import PolarHeat.JacobiFrame

open Filter Real
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
open PDE

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
   {ι : Type} {R : ι → Factor V} {x : V}

variable [Fintype ι]

omit [Fintype ι] in
lemma JacobiFrame.Regular.either (h : JacobiFrame.Regular R x) (i : ι) :
    ⟪(R i).a,x⟫ = 0 ∨ sin (π * ⟪(R i).a,x⟫) ≠ 0 := by
  by_cases he : ⟪(R i).a,x⟫ = 0
  · exact .inl he
  right
  intro hz
  apply h i
  rw [sinc_of_ne_zero (mul_ne_zero pi_pos.ne' he),hz,zero_div]

@[simp] lemma PDE.logAmp_zero (R : ι → Factor V) : logAmp R 0 = 0 := by
  simp [logAmp,logFactor]

lemma PDE.ampSlope_ray (R : ι → Factor V) (x : V) (t : ℝ) :
    ampSlope R (t • x) (t • x) = t * ampSlope R (t • x) x := by
  simp only [ampSlope,real_inner_smul_right,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma PDE.logAmp_ray (R : ι → Factor V) (x : V) (t : ℝ)
    (ht : JacobiFrame.Regular R (t • x)) :
    HasDerivAt (fun s : ℝ => logAmp R (s • x)) (ampSlope R (t • x) x) t := by
  have hh := (logAmp_deriv R x ht.either).comp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [mul_one] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards with s
  rw [Function.comp_apply,← add_smul,add_sub_cancel]

end
end PolarHeat
