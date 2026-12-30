/-
Exactly the axis directions keep their full lengths along all the presented rays.
-/
import PolarHeat.JacobiFrame

open Filter Real Module Finset Submodule
open scoped Topology RealInnerProductSpace

namespace PolarHeat.JacobiFrame
noncomputable section
open PDE
attribute [local instance] normed inner finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Fintype ι]
    {Q : ι → Factor V} (J : JacobiFrame Q) {x : V} {w : J.E}

lemma loss (w : J.E) (x : V) :
    ‖w‖^2 - J.form x w =
    ∑ i, (1-sinc (π*⟪(Q i).a,x⟫)^2) * ‖(J.root i).starProjection w‖^2 := by
  rw [J.resolve,form,add_sub_add_left_eq_sub,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma full_length (hw : w ∈ J.axis.toLinearMap.range) (x : V) :
    J.form x w = ‖w‖^2 := by
  have he := J.resolve w
  rw [starProjection_eq_self_iff.mpr hw] at he
  have hh := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i =>
    ‖(J.root i).starProjection w‖^2) (fun i _ => sq_nonneg _)).mp
      (by linarith only [he])
  rw [form,starProjection_eq_self_iff.mpr hw]
  simp only [fun i => hh i (mem_univ _),mul_zero,sum_const_zero,add_zero]

lemma drop (he : J.form x w = ‖w‖^2) (i : ι) (hz : sinc (π*⟪(Q i).a,x⟫) = 0) :
    (J.root i).starProjection w = 0 := by
  have hh := J.loss w x
  rw [he,sub_self] at hh
  have hd (j : ι) : sinc (π*⟪(Q j).a,x⟫)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _)
  have ht := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (sub_nonneg.mpr (hd j)) (sq_nonneg _))).mp hh.symm i (mem_univ _)
  simpa [hz] using ht

lemma perpendicular (he : ∀ t : ℝ, J.form (t • x) w = ‖w‖^2)
    (i : ι) (hi : ⟪(Q i).a,x⟫ ≠ 0) : (J.root i).starProjection w = 0 := by
  apply J.drop (he (⟪(Q i).a,x⟫)⁻¹) i
  rw [real_inner_smul_right,inv_mul_cancel₀ hi,mul_one,sinc_of_ne_zero pi_pos.ne',sin_pi,zero_div]

lemma axis_of_full (hn : ∀ i, (Q i).a ≠ 0) (he : ∀ x, J.form x w = ‖w‖^2) :
    w ∈ J.axis.toLinearMap.range := by
  have h₀ (i : ι) : (J.root i).starProjection w = 0 :=
    J.perpendicular (x := (Q i).a) (fun t => he _) i (real_inner_self_pos.mpr (hn _)).ne'
  have h := J.resolve w
  simp only [h₀,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sum_const_zero,add_zero] at h
  rw [mem_iff_norm_starProjection]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm

end
end PolarHeat.JacobiFrame
