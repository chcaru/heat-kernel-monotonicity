/-
Second and fourth jets of the comparison functions on the circle.
-/
import ClassicalGroups.ContactOrders

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {f g : ℝ → ℝ} {k : ℕ}

theorem finite_smooth (hf : ContDiff ℝ ∞ f) : ContDiffAt ℝ (k:ℕ∞ω) f 0 :=
  hf.contDiffAt.of_le (by exact_mod_cast (WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤)))

theorem J_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    J k (fun x => f x - g x) = J k f - J k g :=
  iteratedDeriv_fun_sub (finite_smooth hf) (finite_smooth hg)

theorem J_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    J k (fun x => f x + g x) = J k f + J k g :=
  iteratedDeriv_fun_add (finite_smooth hf) (finite_smooth hg)

theorem J_mul (hf : ContDiff ℝ ∞ f) (a : ℝ) : J k (fun x => a * f x) = a * J k f :=
  iteratedDeriv_const_mul a (finite_smooth hf)

theorem P_smooth : ContDiff ℝ ∞ P := by unfold P;fun_prop
theorem P_even (x : ℝ) : P (-x) = P x := by simp [P]
theorem first_P : J 1 P = 0 := odd_zero 1 (by decide) P_even
theorem third_P : J 3 P = 0 := odd_zero 3 (by decide) P_even

theorem circle_jets : J 2 P = 2*π^2 ∧ J 4 P = -8*π^4 := by
  have he : P = fun x : ℝ => (1/2:ℝ) - (1/2)*cos (2*π*x) := by
    ext x;rw [P,sin_sq,mul_assoc,cos_two_mul];ring
  have hc : ContDiff ℝ ∞ (fun x => cos (2*π*x)) := by fun_prop
  have hc' : deriv cos = fun x => -sin x := funext fun x => (hasDerivAt_cos x).deriv
  have hs' : deriv sin = cos := funext fun x => (hasDerivAt_sin x).deriv
  rw [he,J_sub contDiff_const (contDiff_const.mul hc),J_mul hc,
    J_sub contDiff_const (contDiff_const.mul hc),J_mul hc]
  simp only [J,iteratedDeriv_const,iteratedDeriv_comp_const_mul
    (show ContDiff ℝ (↑(2:ℕ)) cos by fun_prop),iteratedDeriv_comp_const_mul
    (show ContDiff ℝ (↑(4:ℕ)) cos by fun_prop),mul_zero]
  norm_num [iteratedDeriv_succ,hc',hs']
  ring_nf
  simp

def model (a b c x : ℝ) := a - b*P x - c*(P x*P x)

theorem model_smooth (a b c : ℝ) : ContDiff ℝ ∞ (model a b c) := by
  unfold model;have := P_smooth;fun_prop

theorem model_even (a b c x : ℝ) : model a b c (-x) = model a b c x := by simp [model,P_even]

theorem model_jet (a b c : ℝ) :
    J 2 (model a b c) = -b*(2*π^2) ∧ J 4 (model a b c) = b*(8*π^4) - c*(24*π^4) := by
  have h (i : ℕ) : J i (model a b c) =
      J i (fun _ => a) - b*J i P - c*J i (fun x => P x*P x) := by
    unfold model
    rw [J_sub (contDiff_const.sub (contDiff_const.mul P_smooth))
      (contDiff_const.mul (P_smooth.mul P_smooth)),J_sub contDiff_const
      (contDiff_const.mul P_smooth),J_mul P_smooth,J_mul (P_smooth.mul P_smooth)]
  have m (i : ℕ) : J i (fun x => P x*P x) =
      ∑ k ∈ range (i+1), i.choose k * J k P * J (i-k) P :=
    iteratedDeriv_fun_mul (finite_smooth P_smooth) (finite_smooth P_smooth)
  rw [h,h,m,m]
  have he : J 0 P = 0 := by simp [J,P_zero]
  have hf (i : ℕ) : J i (fun _ => a) = if i = 0 then a else 0 := iteratedDeriv_const
  norm_num [hf,sum_range_succ,Nat.choose,he,first_P,third_P,circle_jets.1,circle_jets.2]
  ring_nf
  simp
end
end HeatKernel.FirstFoot.Ensemble
