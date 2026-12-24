/-
Rigidity and the coefficient identity from any provisional interlacing choice of zeros.
-/
import FirstFoot.SampleGrowth

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {X U : ℤ → ℝ} {n : ℕ} {c T : ℝ} {F Q : ℂ → ℂ}

theorem vanish_mode (hr : OrderedLift n T X) (ht : 0 < T)
    (hx : Tails X) (hu : Tails U) (hg : Gaps X U) (hf : Growth hx T c F)
    (hd : Differentiable ℂ Q) (hp : Rolls Q) (he : ∀ z, Q z * canon hu c z = F z)
    (k : ℤ) (hk : k ≠ 0) (hk' : k ≠ -1) : coeff Q k = 0 := by
  obtain ⟨a,ha,hl⟩ := high_lines hr ht hx hu hg c
  apply norm_eq_zero.mp
  refine le_antisymm ?_ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  have hm : 0 < min 1 (exp (-c)) := lt_min one_pos (exp_pos _)
  obtain ⟨L,hL⟩ := hf _ (mul_pos (mul_pos hε ha) hm)
  obtain ⟨j,hj⟩ := choose_end ht k hk hk' X L c
  obtain ⟨y,hy,hb⟩ := hl j
  let x := y + j*(2*T)
  obtain ⟨hs,hw⟩ := hj y hy x rfl
  refine coeff_le hd hp k x ε fun t => ?_
  apply le_of_mul_le_mul_right _ (mul_pos ha (radial_pos hu c x))
  calc
    _ ≤ exp (-(k:ℝ)*x) * ‖Q (pt x t)‖ * ‖canon hu c (pt x t)‖ :=
      mul_le_mul_of_nonneg_left (hb t) (by positivity)
    _ = exp (-(k:ℝ)*x) * ‖F (pt x t)‖ := by rw [mul_assoc,← norm_mul,he]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hL j y hy x rfl hs t) (exp_pos _).le).trans (by
      convert! mul_le_mul_of_nonneg_left (mode_compare hx hu hg hw) (mul_pos hε ha).le using 1 <;>
        ring)

theorem identify (hr : OrderedLift n T X) (ht : 0 < T)
    (hx : Tails X) (hu : Tails U) (hg : Gaps X U)
    (hd : Differentiable ℂ F) (hp : Rolls F) (hc : Centered c F)
    (ha : ∀ x : ℝ, (F x).im = 0) (hf : Growth hx T c F)
    (hz : ∀ i, F (pt (U i) π) = 0) (h0 : 0 < (F (pt (X 0) π)).re) :
    Splits U c F := by
  obtain ⟨Q,hQ,hR,he⟩ := divide_product hu hg.strict c hd hp hz
  have hs := two_modes hQ hR (vanish_mode hr ht hx hu hg hf hQ hR he)
  have ht' (z : ℂ) : F z = (coeff Q 0 + coeff Q (-1) * Complex.exp (-z)) * canon hu c z :=
    (he z).symm.trans (congrArg (fun v => v * canon hu c z) (hs z))
  obtain ⟨a,b,hab⟩ := real_coeff hu ha ht'
  have hi : Inside U (X 0) := ⟨(hg 0).2,by simpa using (hg 1).1⟩
  exact normalize hu hg.strict hi hc h0 hab

end Sampling

end
end HeatKernel.FirstFoot
