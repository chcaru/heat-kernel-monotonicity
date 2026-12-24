/-
A transverse Fourier estimate proves simplicity without differentiating an infinite product.
-/
import FirstFoot.SampleZeros

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {F G : ℂ → ℂ} {U : ℤ → ℝ}

theorem Rolls.deriv (hf : Rolls F) (hd : Differentiable ℂ F) : Rolls (_root_.deriv F) := by
  intro z k
  have h := (hd (z+(k:ℂ)*turn)).hasDerivAt.comp_add_const z ((k:ℂ)*turn)
  simp only [hf _ _] at h
  exact h.deriv.symm

theorem norm_deriv_le {a b : ℂ} {f g : ℝ → ℂ} {x C : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x)
    (h0 : f x = 0) (h1 : g x = 0) (h : ∀ t, C * ‖f t‖ ≤ ‖g t‖) :
    C * ‖a‖ ≤ ‖b‖ := by
  refine le_of_tendsto_of_tendsto' (hf.tendsto_slope.norm.const_mul C)
    hg.tendsto_slope.norm fun t => ?_
  simp only [slope_def_module,h0,h1,sub_zero,norm_smul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)

theorem vertical (x t : ℝ) : HasDerivAt (pt x) Complex.I t := by
  unfold pt
  simpa only [one_mul] using!
    (((hasDerivAt_id' (t:ℂ)).comp_ofReal.mul_const Complex.I).const_add (x:ℂ))

theorem simple_at (h : Tails U) (hs : StrictMono U) (c : ℝ) (i : ℤ) :
    deriv (canon h c) (pt (U i) π) ≠ 0 := by
  obtain ⟨δ,hd,hδ⟩ := separate h (U i)
  let C := radial h c (U i) * exp (-(cost δ * cloud U (U i))) / 2
  have hp : 0 < C := half_pos (mul_pos (radial_pos h _ _) (exp_pos _))
  have hm (t : ℝ) : C * ‖1+cis t‖ ≤ ‖canon h c (pt (U i) t)‖ := by
    rw [canon_eval,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radial_pos _ _ _)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (near h hd i (fun j hj => hδ j (hs.injective.ne hj.symm)) t) (radial_pos h c _).le)
    unfold C
    ring
  have hf : HasDerivAt (fun t => 1+cis t) (-Complex.I) π := by
    simpa only [cis,one_mul,Complex.exp_pi_mul_I,neg_one_mul] using
      (((hasDerivAt_id' (π:ℂ)).comp_ofReal.mul_const Complex.I).cexp.const_add (1:ℂ))
  have hg := ((canon_entire h c _).hasDerivAt.comp π (vertical (U i) π))
  have hl := norm_deriv_le hf hg (by simp [cis,Complex.exp_pi_mul_I]) (vanishes h c i) hm
  intro he
  simp [he] at hl
  exact hp.not_ge hl

def Simple (F : ℂ → ℂ) : Prop := ∀ z, F z = 0 → deriv F z ≠ 0

theorem canon_simple (h : Tails U) (hs : StrictMono U) (c : ℝ) : Simple (canon h c) := by
  intro z hz
  obtain ⟨i,k,rfl⟩ := no_other h hs c hz
  have hf : Rolls (canon h c) := rolls_series _ _
  rw [hf.deriv (canon_entire h c) _ k]
  exact simple_at h hs c i

end Sampling

end
end HeatKernel.FirstFoot
