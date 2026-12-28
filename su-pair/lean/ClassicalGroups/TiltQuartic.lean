/-
The fourth cumulant from the tilted mass and the Toda identity.
-/
import ClassicalGroups.CentralTilt

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


theorem J_d (k : ℕ) (f : ℝ → ℝ) : J k (deriv f) = J (k+1) f := by rw [J,J,iteratedDeriv_succ']

theorem exp_fourth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (he : ∀ s, g (-s) = g s) (hz : g 0 = 0) :
    J 4 (fun s => exp (g s)) = J 4 g + 3*(J 2 g)^2 := by
  let F := fun s => exp (g s)
  have hf : ContDiff ℝ ∞ F := hg.exp
  have hd : deriv F = fun s => F s * deriv g s :=
    funext fun s => ((hg.differentiable (by simp) s).hasDerivAt.exp).deriv
  have h0 : J 0 F = 1 := by simp [J,F,hz]
  have h1 := odd_zero 1 (by decide) he
  have h1' : J 1 F = 0 := odd_zero 1 (by decide) fun s => by simp [F,he]
  have h (k : ℕ) : J (k+1) F = ∑ i ∈ range (k+1), k.choose i * J i F * J (k-i+1) g := by
    rw [← J_d,hd]
    simp only [← J_d]
    exact iteratedDeriv_fun_mul (finite_smooth hf) (finite_smooth (ds hg))
  have h2 : J 2 F = J 2 g := by
    simpa [sum_range_succ,h0,h1'] using h 1
  change J (3+1) F = _
  rw [h 3]
  norm_num [sum_range_succ,Nat.choose,h0,h1,h1',h2]
  ring

theorem J_G (ht : 0 < t) (n : ℕ) :
    J 2 (G n t) = 4*t^2*R n t 0 ∧ J 4 (G n t) = 4*t^2*J 2 (R n t) := by
  have he (k : ℕ) : J k (G n t) = t*n*J k (fun s => s^2) +
      J k (L n t) - J k (fun _ => L n t 0) := by
    have h2 : ContDiff ℝ ∞ (fun s : ℝ => s^2) := by fun_prop
    unfold G
    rw [J_sub ((contDiff_const.mul h2).add (log_smooth n ht)) contDiff_const,
      J_add (contDiff_const.mul h2) (log_smooth n ht),J_mul h2]
  rw [he,he,fourth ht]
  have hh : J 2 (L n t) = 4*t^2*R n t 0-2*n*t := by
    rw [J,iteratedDeriv_succ,iteratedDeriv_one,L_second ht]
  rw [hh]
  norm_num [J,iteratedDeriv_pow,iteratedDeriv_const,Nat.descFactorial]
  ring

theorem curvature (ht : 0 < t) (n : ℕ) :
    J 2 (R (n+1) t) = 4*t^2*R (n+1) t 0*(R n t (1/2)+R (n+2) t (1/2)-2*R (n+1) t 0) := by
  have he : J 2 (fun s => log (R (n+1) t s)) =
      4*t^2*(R n t (1/2)+R (n+2) t (1/2)-2*R (n+1) t 0) := by
    let a := fun s : ℝ => L n t (s + -(1/2))
    let b := fun s : ℝ => L (n+2) t (s + 1/2)
    have ha : ContDiff ℝ ∞ a := (log_smooth _ ht).comp (contDiff_id.add contDiff_const)
    have hb : ContDiff ℝ ∞ b := (log_smooth _ ht).comp (contDiff_id.add contDiff_const)
    rw [log_toda ht]
    change J 2 (fun s => a s + b s - 2*L (n+1) t s) = _
    rw [J_sub (ha.add hb) (contDiff_const.mul (log_smooth _ ht)),J_add ha hb,J_mul (log_smooth _ ht)]
    simp only [a,b,J,iteratedDeriv_comp_add_const,zero_add]
    simp only [iteratedDeriv_succ,iteratedDeriv_zero,L_second ht,R_even ht]
    push_cast;ring
  have hh : deriv (R (n+1) t) 0 = 0 := by
    simpa [J] using odd_zero 1 (by decide) (R_even ht (n+1))
  rw [J,iteratedDeriv_succ,iteratedDeriv_one,second_log (R_smooth ht _) (R_pos ht _),
    hh,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,div_eq_iff (R_pos ht _ _).ne'] at he
  rw [J,iteratedDeriv_succ,iteratedDeriv_one,he];ring

theorem lower_order {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) (k : ℕ) : ContDiff ℝ (↑k) g :=
  h.of_le (by exact_mod_cast (WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤)))

theorem fourth_sum (ht : 0 < t) (n : ℕ) :
    HasSum (fun m : Config (n+1) => law t 0 m*S 0 m^4)
      (R (n+1) t 0*(R n t (1/2)+R (n+2) t (1/2)+R (n+1) t 0)) := by
  have hg : ContDiff ℝ ∞ (G (n+1) t) := by
    have := log_smooth (n+1) ht
    unfold G;fun_prop
  have he := exp_fourth hg (fun x => by simp [G,even_L ht]) (by simp [G])
  rw [← A_eq ht,(J_G ht _).1,(J_G ht _).2,curvature ht n] at he
  have ha : ContDiff ℝ (↑(4:ℕ)) (A (n+1) t) :=
    lower_order ((law_tilts ht (n+1)).smooth 0) 4
  simp only [J,iteratedDeriv_comp_const_mul ha,mul_zero] at he
  suffices h : J 4 (A (n+1) t) =
      R (n+1) t 0*(R n t (1/2)+R (n+2) t (1/2)+R (n+1) t 0) by
    rw [← h];exact tilted_jet (law_tilts ht _) 4
  rw [J]
  apply mul_left_cancel₀ (show (-2*t)^4 ≠ 0 by positivity)
  linarith only [he]
end
end HeatKernel.FirstFoot.Ensemble
