/-
An inequality for the centered variance coupling three adjacent sizes.
-/
import ClassicalGroups.ShiftCurvature

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def deficit (t : ℝ) (n : ℕ) := -J 2 (L n t)
def margin (t : ℝ) (n : ℕ) := π^2 - 2*n*t + deficit t n

theorem deficit_pos (hn : 0 < n) (ht : 0 < t) : 0 < deficit t n :=
  neg_pos.mpr (central_jets hn ht).1

theorem deficit_zero (ht : 0 < t) : deficit t 0 = 0 := by
  simp [deficit,J,L_empty ht]

theorem deficit_nn (ht : 0 < t) (n : ℕ) : 0 ≤ deficit t n := by
  rcases n.eq_zero_or_pos with rfl|h
  · exact (deficit_zero ht).ge
  exact (deficit_pos h ht).le

theorem margin_eq (ht : 0 < t) (n : ℕ) : margin t n = π^2-4*t^2*R n t 0 := by
  unfold margin deficit
  rw [J,iteratedDeriv_succ,iteratedDeriv_one,L_second ht]
  ring

theorem R_smooth (ht : 0 < t) (n : ℕ) : ContDiff ℝ ∞ (R n t) := by
  have hh : R n t = fun s => (deriv (deriv (L n t)) s + 2*n*t)/(4*t^2) := by
    ext s
    rw [L_second ht,sub_add_cancel,mul_div_cancel_left₀ _ (by positivity)]
  rw [hh]
  exact ((ds (ds (log_smooth n ht))).add contDiff_const).div_const _

theorem fourth (ht : 0 < t) (n : ℕ) : J 4 (L n t) = 4*t^2*J 2 (R n t) := by
  have he : J 4 (L n t) = J 2 (deriv (deriv (L n t))) := by simp only [J,iteratedDeriv_succ',
    iteratedDeriv_zero]
  rw [he,L_second ht,J_sub (contDiff_const.mul (R_smooth ht n)) contDiff_const,
    J_mul (R_smooth ht n)]
  simp [J,iteratedDeriv_succ]

theorem recurrence (ht : 0 < t) (n : ℕ) :
    (π^2-margin t (n+1)) * (deficit t n + deficit t (n+2) + 2*deficit t (n+1)) <
      4*π^2*deficit t (n+1) := by
  have he : deficit t n + deficit t (n+2) + 2*deficit t (n+1) ≤
      J 2 (fun s => log (R (n+1) t s)) := by
    let a := fun s : ℝ => L n t (s + -(1/2))
    let b := fun s : ℝ => L (n+2) t (s + 1/2)
    have ha : ContDiff ℝ ∞ a := (log_smooth _ ht).comp (contDiff_id.add contDiff_const)
    have hb : ContDiff ℝ ∞ b := (log_smooth _ ht).comp (contDiff_id.add contDiff_const)
    rw [log_toda ht]
    change _ ≤ J 2 (fun s => a s + b s - 2*L (n+1) t s)
    rw [J_sub (ha.add hb) (contDiff_const.mul (log_smooth _ ht)),J_add ha hb,J_mul (log_smooth _ ht)]
    have hx (j : ℕ) (s : ℝ) : J 2 (fun x => L j t (x+s)) = iteratedDeriv 2 (L j t) s := by
      simp only [J,iteratedDeriv_comp_add_const,zero_add]
    unfold a b deficit
    rw [hx,hx]
    linarith [shifted ht n _ (Or.inr rfl),shifted ht (n+2) _ (Or.inl rfl)]
  have hr := R_pos ht n 0
  have hh := (central_jets (Nat.succ_pos n) ht).2
  rw [fourth ht] at hh
  rw [J,iteratedDeriv_succ,iteratedDeriv_one,second_log (R_smooth ht _) (R_pos ht _)] at he
  have hs := le_trans he (sub_le_self _ (sq_nonneg _))
  rw [le_div_iff₀ hr] at hs
  rw [margin_eq ht,sub_sub_cancel]
  change _ < 4*π^2*(-J 2 (L (n+1) t))
  have hh' : J 2 (R (n+1) t) = deriv (deriv (R (n+1) t)) 0 := by simp [J,iteratedDeriv_succ]
  rw [hh'] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hs (sq_nonneg t)]
end
end HeatKernel.FirstFoot.Ensemble
