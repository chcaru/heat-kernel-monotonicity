/-
An entire function exponentially small on a real ball remains so
on a smaller complex ball if its growth is at most exponential in
the same parameter. Test a line above each point of the real slice.
-/
import AnalyticMix.Barrier
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Finset Filter Real
open scoped Topology ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Metric

abbrev Plane (d : ℕ) := Fin d → ℂ

variable {d : ℕ} {F : Plane d → ℂ} {s r A B t : ℝ}

def embed (d : ℕ) : (Fin d → ℝ) →L[ℝ] Plane d :=
  ContinuousLinearMap.pi fun i =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

theorem embed_apply (x : Fin d → ℝ) (i : Fin d) : embed d x i = (x i:ℂ) := rfl

theorem embed_bound {x : Fin d → ℝ} {a : ℝ} (ha : 0 ≤ a) (hx : ‖x‖ ≤ a) :
    ‖embed d x‖ ≤ a := by
  rw [pi_norm_le_iff_of_nonneg ha]
  intro i
  rw [embed_apply,Complex.norm_real]
  exact (norm_le_pi_norm x i).trans hx

theorem slice (hr : 0 < r) (hs : s ∈ Set.Ioc (0:ℝ) 1)
    {z : Plane d} (hz : z ∈ closedBall (0:Plane d) (s*(r/2))) :
    ∃ x y : Fin d → ℝ, ‖x‖ ≤ r/2 ∧ ‖y‖ ≤ r/2 ∧
      embed d x + ((s:ℂ)*Complex.I) • embed d y = z := by
  rw [mem_closedBall,dist_zero_right] at hz
  have ht := hs.1
  have hx : ‖z‖ ≤ r/2 := hz.trans (mul_le_of_le_one_left (by positivity) hs.2)
  refine ⟨fun i => (z i).re,fun i => (z i).im/s,?_,?_,?_⟩
  · rw [pi_norm_le_iff_of_nonneg (half_pos hr).le]
    intro i
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm z i).trans hx)
  · rw [pi_norm_le_iff_of_nonneg (half_pos hr).le]
    intro i
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht,div_le_iff₀ ht,mul_comm]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm z i).trans hz)
  funext i
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [Pi.add_apply,Pi.smul_apply,embed_apply,embed_apply,smul_eq_mul,Complex.ofReal_div]
  rw [show (s:ℂ) * Complex.I * ((z i).im/s) = ((z i).im:ℂ)*Complex.I by field_simp]
  exact Complex.re_add_im _

theorem lift_bound (ha : 0 < A) (hb : 0 < B) (ht : 0 < t)
    (h : Differentiable ℂ F) (hr : 0 < r)
    (hc : ∀ z ∈ closedBall (0:Plane d) r, ‖F z‖ ≤ exp (B/t))
    (he : ∀ x ∈ closedBall (0:Fin d → ℝ) r, ‖F (embed d x)‖ ≤ exp (-A/t))
    (hs : s ∈ Set.Ioc (0:ℝ) 1) (hl : 4*(A+B)*s ≤ A)
    (z : Plane d) (hz : z ∈ closedBall (0:Plane d) (s*(r/2))) :
    ‖F z‖ ≤ exp (-(A/2)/t) := by
  obtain ⟨x,y,hx,hy,hz'⟩ := slice hr hs hz
  let L := fun w : ℂ => embed d x + w • embed d y
  rw [← hz']
  refine propagated ha hb ht (h.comp (show Differentiable ℂ L by unfold L; fun_prop))
    ?_ ?_ hs hl
  · intro w hw
    apply hc
    rw [mem_closedBall,dist_zero_right]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have h1 := embed_bound (half_pos hr).le hx
    have h2 := (mul_le_of_le_one_left (norm_nonneg _) hw).trans
      (embed_bound (half_pos hr).le hy)
    linarith
  intro w hw hw'
  have hd : (w.re:ℂ) = w := Complex.ext rfl (by simpa using hw'.symm)
  have hu : L w = embed d (x + w.re • y) := by
    unfold L
    rw [map_add,map_smul,← Complex.coe_smul,hd]
  rw [Function.comp_apply,hu]
  apply he
  rw [mem_closedBall,dist_zero_right]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have h2 := (mul_le_of_le_one_left (norm_nonneg y) ((Complex.abs_re_le_norm w).trans hw)).trans hy
  linarith

theorem small_height (ha : 0 < A) (hb : 0 < B) :
    ∃ s ∈ Set.Ioc (0:ℝ) 1, 4*(A+B)*s ≤ A := by
  have hp : 0 < 4*(A+B) := by positivity
  refine ⟨A / (4*(A+B)),⟨div_pos ha hp,(div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩
  rw [mul_div_cancel₀ _ hp.ne']

end
end HeatKernel.FirstFoot.AnalyticMix
