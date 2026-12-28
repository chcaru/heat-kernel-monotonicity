/-
An absolute upper bound on the complex disk and a positive lower bound on the real axis.
-/
import ClassicalGroups.Plateau

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


theorem norm_error (p : Plateau n T) (hz : z ∈ Metric.ball (T:ℂ) (T/4)) :
    ‖normalized n z - model n (n-1) (argument n z)‖ ≤ exp (-T/4) := by
  obtain ⟨hz',_,hf⟩ := disk_arg p (Metric.ball_subset_closedBall hz)
  rw [normalized,← reversal p.npos hz',← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hf).trans ((tail_one p.toWindow).2 z hz)

def roof := exp 16 + 1
def floorVal := exp (-16)/2

theorem normalized_bounds (p : Plateau n T) :
    AnalyticBound (normalized n) T (T/4) roof := by
  constructor
  · have h : DifferentiableOn ℂ (fun z => laguerre n z) (Metric.ball (T:ℂ) (T/4)) := by
      unfold laguerre;fun_prop
    have e := (tail_one p.toWindow).1.add h
    simp only [Pi.add_def,sub_add_cancel] at e
    unfold normalized
    refine DifferentiableOn.mul ?_ e
    unfold reverseFactor
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz => pow_ne_zero _
      (mul_ne_zero (by norm_num) (disk_arg p (Metric.ball_subset_closedBall hz)).1)
  intro z hz
  have he := (model_bound (argument n z) p.npos (Nat.sub_le n 1)).trans
    (exp_le_exp.mpr (disk_arg p (Metric.ball_subset_closedBall hz)).2.1)
  have h := (norm_error p hz).trans (exp_le_one_iff.mpr (by linarith [p.pos]))
  unfold roof
  linarith [norm_sub_norm_le (normalized n z) (model n (n-1) (argument n z))]

theorem exp_error (p : Plateau n T) :
    ‖Complex.exp (argument n T) - normalized n T‖ ≤ floorVal := by
  have ht := p.pos
  have hn := p.npos
  have h : (0:ℝ) < n := by positivity
  have hz : (T:ℂ) ∈ Metric.ball (T:ℂ) (T/4) := Metric.mem_ball_self (by positivity)
  have he := (disk_arg p (Metric.ball_subset_closedBall hz)).2.1
  have hu := model_error hn (Nat.sub_le n 1) he
  have hp := norm_error p hz
  rw [norm_sub_rev] at hp
  rw [arg_norm,Nat.cast_sub hn,Nat.cast_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    at hu
  have hl : exp (-T/4) ≤ 4/T := by
    rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    rw [div_mul_eq_mul_div,le_div_iff₀ ht];linarith [add_one_le_exp (T/4)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hu hp).trans ?_)
  refine (add_le_add le_rfl hl).trans ?_
  unfold floorVal
  have heq : ((n:ℝ) - (n - 1) + 1) / n * ((n:ℝ)^2/(2*T)) * exp 64 + 4/T =
      (exp 64*n+4)/T := by field_simp;ring
  rw [heq,div_le_iff₀ ht]
  have hc : (2:ℝ) ≤ n := by exact_mod_cast p.hn
  linarith [p.small]


theorem normalized_lower (p : Plateau n T) : floorVal ≤ normalizedR n T := by
  have ht := p.pos
  have hz : (T:ℂ) ∈ Metric.ball (T:ℂ) (T/4) := Metric.mem_ball_self (by positivity)
  have he := (disk_arg p (Metric.ball_subset_closedBall hz)).2.1
  have h := (Complex.re_le_norm _).trans (exp_error p)
  have hl : -16 ≤ (argument n T).re := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  have eq : argument n T = ↑((n:ℝ)^2/(-2*T):ℝ) := by unfold argument;push_cast;rfl
  rw [Complex.sub_re,normalized_real p.npos,Complex.ofReal_re,eq,← Complex.ofReal_exp,
    Complex.ofReal_re] at h
  rw [eq,Complex.ofReal_re] at hl
  unfold floorVal at *
  linarith [exp_le_exp.mpr hl]
end
end HeatKernel.FirstFoot.ShortTime
