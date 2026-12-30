/-
Uniform bounds for repeated derivatives along a vector of arbitrary length.
-/
import PolarHeat.LocalParameterRule

open Filter Real Set
open scoped Topology ContDiff

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → F} {x v : E}

def chain (v : E) (f : E → F) : ℕ → E → F
  | 0 => f
  | n+1 => fun x => fderiv ℝ (chain v f n) x v

lemma chain_smooth (h : ContDiff ℝ ∞ f) (v : E) (n : ℕ) :
    ContDiff ℝ ∞ (chain v f n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact (ih.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).clm_apply contDiff_const

lemma chain_linear (h : ContDiff ℝ ∞ f) (L : F →L[ℝ] Y) (v : E) (n : ℕ) :
    chain v (fun x => L (f x)) n = fun x => L (chain v f n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,ih]
    funext x
    have he := L.hasFDerivAt.comp x ((chain_smooth h v n).differentiable (by simp) x).hasFDerivAt
    exact congrArg (fun K : E →L[ℝ] Y => K v) he.fderiv

lemma chain_succ (v : E) (f : E → F) (n : ℕ) :
    chain v f (n+1) = chain v (fun x => fderiv ℝ f x v) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain,ih];rfl

lemma chain_bound (n : ℕ) (h : ContDiff ℝ ∞ f) (k : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ v x, ‖chain v f n x‖ ≤ C * ‖v‖^n := by
  induction n generalizing F with
  | zero =>
    obtain ⟨M,hM⟩ := k.exists_bound_of_continuous h.continuous
    refine ⟨|M|+1,by positivity,fun v x => ?_⟩
    rw [chain,pow_zero,mul_one]
    exact (hM x).trans ((le_abs_self _).trans (by simp))
  | succ n ih =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ f) := h.fderiv_right (by simp)
    obtain ⟨C,hC,hv⟩ := ih hd (k.fderiv ℝ)
    refine ⟨C,hC,fun v x => ?_⟩
    rw [chain_succ]
    have he := chain_linear hd (ContinuousLinearMap.apply ℝ F v) v n
    rw [show chain v (fun x => fderiv ℝ f x v) n = _ from he,pow_succ,← mul_assoc]
    exact ((chain v (fderiv ℝ f) n x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hv v x) (norm_nonneg _))
end
end PolarHeat.Stratum
