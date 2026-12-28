/-
Relate the sign of the exact series derivative to the physical time derivative.
-/
import ClassicalGroups.NormalizationDerivative

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section

open ShortTime

variable {m n i j k r : ℕ} {T x y z : ℝ} {a b c : Box}

open EdgeJets

theorem deg_large (hn : 5 ≤ m+1) : (5:ℝ) ≤ ↑(m+1:ℕ) := by exact_mod_cast hn

theorem wide (hn : 5 ≤ m+1) (ht : (↑(m+1:ℕ):ℝ) ≤ T) : EdgeRange m T := by
  refine ⟨?_,by linarith [deg_large hn]⟩
  push_cast at ht
  linarith

theorem score_identity (hn : 5 ≤ m+1) (ht : (↑(m+1:ℕ):ℝ) < T) :
    deriv (F (0:Fin (m+1))) (π^2/T) =
      -(prefactor m T/π^2)*G m T := by
  have hw := wide hn ht.le
  have hf := hw.pos
  have hp := prefactor_pos m hf
  have hd := factor_diff m hf
  have hv := ((Transitions.time_analytic (by omega : 2 ≤ m+1) 0 (π^2/T)
    (flip_pos hf)).differentiableAt.hasDerivAt).comp T (invert hf)
  have h : HasDerivAt (actual m 0)
      ((deriv (F (0:Fin (m+1))) (π^2/T)*(-(π^2/T)/T)*prefactor m T -
        F (0:Fin (m+1)) (π^2/T) *
        (prefactor m T * (drift (↑(m+1:ℕ)) (π^2) T / T^2))) / (prefactor m T)^2) T := by
    refine (hv.div hd hp.ne').congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with x hx
    have he := wide hn (le_of_lt hx)
    simp only [Pi.div_apply,Function.comp_apply,at_center he]
    rw [mul_div_cancel_left₀ _ (prefactor_pos m he.pos).ne']
  rw [G,score,h.deriv,at_center hw]
  field_simp
  ring

theorem central_sign (hn : 5 ≤ m+1) (ht : (↑(m+1:ℕ):ℝ) < π^2/t) :
    deriv (F (0:Fin (m+1))) t =
      -(prefactor m (π^2/t)/π^2)*G m (π^2/t) := by
  simpa only [ShortTime.flip_flip] using score_identity hn ht

namespace Root
variable (h : Root m T)
include h

theorem window : EdgeRange m T := wide h.degree h.strict.le
theorem pos : 0 < T := h.window.pos
theorem time_bound : π^2/T < 3*π^2/(↑(m+1:ℕ):ℝ)^2 := by
  rw [div_lt_div_iff₀ h.pos (by positivity)]
  linarith [mul_lt_mul_of_pos_left h.bound (by positivity : 0 < π^2)]

theorem critical :
    deriv (F (0:Fin (m+1))) (π^2/T) = 0 ∧ deriv (deriv (F (0:Fin (m+1)))) (π^2/T) < 0 := by
  refine ⟨by rw [score_identity h.degree h.strict,h.zero,mul_zero],?_⟩
  obtain ⟨u,hu,hd⟩ := h.slope
  have a := ((((factor_diff m h.pos).div_const (π^2)).neg).fun_mul hd)
  have he : HasDerivAt (deriv (F (0:Fin (m+1))) ∘ (fun x => π^2/x))
      (-(prefactor m T/π^2)*u) T := by
    have e : deriv (F (0:Fin (m+1))) ∘ (fun x => π^2/x) =ᶠ[𝓝 T]
        fun x => -(prefactor m x/π^2)*G m x := by
      filter_upwards [lt_mem_nhds h.strict] with x hx
      exact score_identity h.degree hx
    simpa only [h.zero,mul_zero,zero_add,Pi.neg_apply] using a.congr_of_eventuallyEq e
  have h2 := (Transitions.time_analytic (by have := h.degree;omega : 2 ≤ m+1)
    0 (π^2/T) (flip_pos h.pos)).deriv.differentiableAt.hasDerivAt.comp T (invert h.pos)
  have hz := h2.unique he
  have hl := (neg_neg_of_pos (div_pos (prefactor_pos m h.pos) (sq_pos_of_pos pi_pos)))
  have hp := mul_pos_of_neg_of_neg hl hu
  rw [← hz] at hp
  exact neg_of_mul_pos_left hp (div_neg_of_neg_of_pos (neg_neg_of_pos (flip_pos h.pos)) h.pos).le

theorem early (ht : 0 < t) (he : t < π^2/T) : 0 < deriv (F (0:Fin (m+1))) t := by
  have hh : T < π^2/t := by rw [lt_div_iff₀ ht];linarith [(lt_div_iff₀ h.pos).mp he]
  rw [central_sign h.degree (h.strict.trans hh)]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (div_pos (prefactor_pos m (flip_pos ht))
    (sq_pos_of_pos pi_pos))) (h.after _ hh)

theorem after_peak (he : π^2/T < t) (hu : (↑(m+1:ℕ):ℝ) < π^2/t) :
    deriv (F (0:Fin (m+1))) t < 0 := by
  have ht := (flip_pos h.pos).trans he
  have hh : π^2/t < T := by rw [div_lt_iff₀ ht];linarith [(div_lt_iff₀ h.pos).mp he]
  rw [central_sign h.degree hu]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (prefactor_pos m (flip_pos ht))
    (sq_pos_of_pos pi_pos))) (h.before _ hu hh)

end Root
end
end HeatKernel.FirstFoot.CentralCheck.Bounds
