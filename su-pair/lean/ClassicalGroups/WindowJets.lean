/-
Logarithmic derivative estimates with the full analytic remainder included.
-/
import ClassicalGroups.PrincipalJets

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


def principal (n : ℕ) := P n (n-1)

theorem principal_est (w : Range n T) :
    HasDerivAt (principal n) (deriv (principal n) T) T ∧
    HasDerivAt (deriv (principal n)) (deriv (deriv (principal n)) T) T ∧
    0 ≤ T*deriv (principal n) T ∧ T*deriv (principal n) T ≤ n/6 * principal n T ∧
    T^2 * deriv (deriv (principal n)) T ≤ (n:ℝ)^2/36 * principal n T := by
  have hn := w.degree
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  have h := first_price w (a:=k+2) (b:=k+1) (by omega) (by omega)
  exact ⟨(P_deriv (k+2) (k+1) w.pos).differentiableAt.hasDerivAt,
    (P_second (k+1) k w.pos).differentiableAt.hasDerivAt,h.1,h.2,
    second_price w (a:=k+1) (b:=k) le_rfl (by omega)⟩

theorem split_near (w : Range n T) :
    normalizedR n =ᶠ[𝓝 T] (fun x => principal n x + err n x) := by
  filter_upwards [lt_mem_nhds w.pos] with x hx
  exact split_eq w.npos hx

theorem jets (w : Range n T) :
    HasDerivAt (normalizedR n) (deriv (normalizedR n) T) T ∧
    HasDerivAt (deriv (normalizedR n)) (deriv (deriv (normalizedR n)) T) T ∧
    deriv (normalizedR n) T = deriv (principal n) T + deriv (err n) T ∧
    deriv (deriv (normalizedR n)) T = deriv (deriv (principal n)) T + deriv (deriv (err n)) T := by
  obtain ⟨h1,h2,_⟩ := principal_est w
  obtain ⟨h3,h4,_⟩ := analytic_err w
  have ha := (h1.fun_add h3).congr_of_eventuallyEq (split_near w)
  have hb := (h2.fun_add h4).congr_of_eventuallyEq
    (show deriv (normalizedR n) =ᶠ[𝓝 T] (fun x => deriv (principal n) x + deriv (err n) x) from by
      filter_upwards [(split_near w).deriv,lt_mem_nhds w.pos,
        Complex.continuous_ofReal.continuousAt (x:=T) (Metric.ball_mem_nhds (T:ℂ) zero_lt_one)]
        with x he hx hz
      have hp : DifferentiableAt ℝ (principal n) x := by
        have hn := w.degree
        obtain ⟨k,e⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
        rw [e]; exact (P_deriv (k+1) k hx).differentiableAt
      have hq : DifferentiableAt ℝ (err n) x := ((error_bound w).1.differentiableAt
        (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.real_of_complex.differentiableAt
      rw [he]
      exact (hp.hasDerivAt.fun_add hq.hasDerivAt).deriv)
  exact ⟨ha.differentiableAt.hasDerivAt,hb.differentiableAt.hasDerivAt,ha.deriv,hb.deriv⟩


theorem relative (w : Range n T) :
    5000*small n ≤ normalizedR n T ∧ principal n T ≤ (5/4)*normalizedR n T := by
  have hh : 10000*small n ≤ principal n T := by
    rw [small,mul_div_cancel₀ _ (by norm_num)]
    exact cover w (by omega) (by omega)
  have he := (abs_le.mp ((norm_err w).trans (error_le w))).1
  rw [(split_near w).eq_of_nhds]
  constructor <;> linarith [small_pos n]

theorem bounds (w : Range n T) :
    -(1/10) ≤ ShortTime.correction n T ∧ ShortTime.correction n T ≤ n/4 ∧
    T^2 * deriv (deriv (normalizedR n)) T ≤ (n:ℝ)^2/18 * normalizedR n T := by
  obtain ⟨_,_,h0,h1,h2⟩ := principal_est w
  obtain ⟨_,_,h3,h4⟩ := analytic_err w
  have hi := relative w
  have hp := normalized_pos w.npos w.pos
  have hs := small_error w
  have hs' : T*error n T ≤ small n := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (error_pos w).le) hs
    nlinarith [w.size]
  have hd := mul_le_mul_of_nonneg_left (abs_le.mp h3).1 w.pos.le
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp h3).2 w.pos.le
  have hv := mul_le_mul_of_nonneg_left (abs_le.mp h4).2 (sq_nonneg T)
  have hn := w.real
  rw [ShortTime.correction,le_div_iff₀ hp,div_le_iff₀ hp,(jets w).2.2.1,(jets w).2.2.2]
  refine ⟨by linarith [small_pos n],?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hi.2 w.nreal.le,
      mul_le_mul_of_nonneg_right hn hp.le]
  linarith [mul_le_mul_of_nonneg_left hi.2 (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hn 2) hp.le]
end
end HeatKernel.FirstFoot.EarlyPeak
