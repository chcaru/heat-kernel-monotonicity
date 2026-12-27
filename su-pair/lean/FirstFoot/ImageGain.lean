/-
One image gains to first order under translation in time.
-/
import FirstFoot.VelocityContact

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

theorem OrderedLift.separation {n : ℕ} {T : ℝ} {X : ℤ → ℝ} (hr : OrderedLift n T X)
    (hn : 0 < n) : ∃ d > 0, Separated X d := by
  obtain ⟨i,_,hi⟩ := (Ico (0:ℤ) n).exists_min_image (spacing X)
    ⟨0,mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨spacing X i, hr.spacing_pos i, separated_of_steps fun k => ?_⟩
  have h := hi ((k+1)%n) (mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega),
    Int.emod_lt_of_pos _ (by omega)⟩)
  rw [hr.spacing_mod] at h
  simpa only [spacing,add_sub_cancel_right] using h

namespace GapOrder

variable {X : ℤ → ℝ} {i j k : ℤ} {T : ℝ}

theorem drop_deriv {x : ℝ} (hx : 0 < x) (T : ℝ) :
    HasDerivAt (fun t => drop x (2*(t-T))) (2*stiffness x) T := by
  have hh := (((hasDerivAt_id' T).sub_const T).const_mul 2).const_add x
  have hd := (force_deriv hx).comp_of_eq T hh (by simp)
  apply (hd.const_sub (force x)).congr_deriv
  ring

theorem gain_deriv (hx : StrictMono X) (hij : i < j) (hk : k < i) (T : ℝ) :
    ∃ a > 0, HasDerivAt (fun t => gain X i j k (2*(t-T))) a T := by
  have h₁ := sub_pos.mpr (hx hk)
  have h₂ := sub_pos.mpr (hx (hk.trans hij))
  refine ⟨_, ?_, (drop_deriv h₁ T).fun_sub (drop_deriv h₂ T)⟩
  linarith only [stiffness_strict h₁ h₂ (sub_lt_sub_right (hx hij) (X k))]

end GapOrder

end
end HeatKernel.FirstFoot
