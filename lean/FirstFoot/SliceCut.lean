/-
A summable error estimate uniform in a varying tilt approaching the two dominant lifts.
-/
import FirstFoot.EndCost

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {L R δ t w y : ℝ} {j : ℤ}

theorem atom_bound (σ k : ℕ) (ht : 1 ≤ t) (hw : δ ≤ cost w (j+y)-cost w y)
    (hu : cost L (j+y)-cost L y ≤ cost w (j+y)-cost w y) :
    ‖scaledAtom σ k 0 y w t j‖ ≤
      exp (-(t-1)*δ)*‖scaledAtom σ k 0 y L 1 j‖ := by
  rw [scaled_expr,scaled_expr,Int.cast_zero,zero_add,norm_mul _ (exp _),norm_mul _ (exp _),
    Real.norm_eq_abs (exp _),Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _),
    abs_of_pos (exp_pos _),mul_left_comm (exp _)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← exp_add,exp_le_exp]
  linarith only [hu,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht)]

theorem uniform_cut (σ k : ℕ) (hδ : 0 < δ) {v G : ℝ → ℝ} {g : ℝ → ℤ → ℝ}
    (hv : ∀ᶠ t in atTop, v t ∈ Set.Icc L R) (hg : ∀ t, HasSum (g t) (G t))
    (hj : ∀ t j, scaledAtom σ k 0 y (v t) t j = g t j ∨
      g t j = 0 ∧ ∀ a ∈ Set.Icc L R, δ ≤ cost a (j+y)-cost a y) :
    Fast (fun t => exp (t*cost (v t) y)*moment σ k y t (v t*t) - G t) 0 := by
  let u (a : ℝ) (i : ℤ) := ‖scaledAtom σ k 0 y a 1 i‖
  have hu (a : ℝ) : Summable (u a) := (scaled_sum σ k 0 y a one_pos).summable.norm
  let C := ∑' i, (u L i + u R i)
  intro p
  have hk := (Fast.rate hδ p).mul_const C
  rw [zero_mul] at hk
  apply squeeze_zero_norm' _ hk
  filter_upwards [eventually_ge_atTop (1:ℝ),hv] with t ht htv
  have hd := (scaled_sum σ k 0 y (v t) (zero_lt_one.trans_le ht)).sub (hg t)
  simp only [Int.cast_zero,zero_add] at hd
  rw [sub_zero,norm_mul,Real.norm_eq_abs (t^p),abs_of_nonneg (by positivity : 0 ≤ t^p),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ t^p)
  unfold C
  rw [← hd.tsum_eq,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hd.summable.norm).trans
    (hd.summable.norm.tsum_le_tsum (fun i => ?_) (((hu L).add (hu R)).mul_left _))
  rcases hj t i with he|⟨he,hi⟩
  · rw [he,sub_self,norm_zero]
    unfold u
    positivity
  rw [he,sub_zero]
  rcases le_total (i:ℝ) 0 with hi'|hi'
  · refine (atom_bound σ k ht (hi _ htv) (L := L) ?_).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (exp_pos _).le)
    unfold cost
    linarith only [mul_nonpos_of_nonpos_of_nonneg hi' (sub_nonneg.mpr htv.1)]
  refine (atom_bound σ k ht (hi _ htv) (L := R) ?_).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (exp_pos _).le)
  unfold cost
  linarith only [mul_nonneg hi' (sub_nonneg.mpr htv.2)]

end SliceLimit

end
end HeatKernel.FirstFoot
