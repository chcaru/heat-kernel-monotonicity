/-
First and second derivative bounds from adjacent Laguerre ratios.
-/
import ClassicalGroups.TailJets

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


variable {a b : ℕ}

theorem scale_ratio (w : Range n T) (ha : a ≤ n) (hb : b ≤ n) :
    0 ≤ (a:ℝ)*b/(2*T) ∧ (a:ℝ)*b/(2*T) ≤ n/12 := by
  have ht := w.pos
  have he : (a:ℝ)*b ≤ n*n := by exact_mod_cast Nat.mul_le_mul ha hb
  exact ⟨by positivity,by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left w.rank w.nreal.le]⟩

theorem first_price (w : Range n T) (ha : a < n) (hb : b < n) :
    0 ≤ T*deriv (P (a+1) (b+1)) T ∧
    T*deriv (P (a+1) (b+1)) T ≤ n/6 * P (a+1) (b+1) T := by
  have ht := w.pos
  have hh := pair w (by omega : a < n+3) (by omega : b < n+3)
  have hp := (step_bound w (by omega : a ≤ n+3) (by omega : b ≤ n+3)).1
  obtain ⟨hl,hu⟩ := scale_ratio w ha hb
  rw [(P_deriv a b ht).deriv,← mul_assoc,
    show T * ((↑(a+1:ℕ):ℝ)*↑(b+1:ℕ)/(2*T^2)) = ↑(a+1:ℕ)*↑(b+1:ℕ)/(2*T) by field_simp]
  exact ⟨mul_nonneg hl hp.le,by linarith [mul_le_mul hu hh hp.le (by positivity : (0:ℝ) ≤ n/12)]⟩

theorem P_second (a b : ℕ) (ht : 0 < T) :
    HasDerivAt (deriv (P (a+2) (b+2)))
      ((↑(a+2:ℕ)*↑(b+2:ℕ)/(2*T)) * (T*deriv (P (a+1) (b+1)) T) / T^2 -
        (↑(a+2:ℕ)*↑(b+2:ℕ)/T^3)*P (a+1) (b+1) T) T := by
  have h : HasDerivAt (fun t : ℝ => (↑(a+2:ℕ):ℝ)*↑(b+2:ℕ)/(2*t^2))
      (-(↑(a+2:ℕ)*↑(b+2:ℕ)/T^3)) T := by
    refine ((hasDerivAt_const T (↑(a+2:ℕ)*↑(b+2:ℕ):ℝ)).div
      (((hasDerivAt_id' T).pow 2).const_mul 2) (by dsimp;positivity)).congr_deriv ?_
    norm_num;field_simp
  refine ((h.fun_mul (P_deriv a b ht).differentiableAt.hasDerivAt).congr_of_eventuallyEq
    ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with t h
    exact (P_deriv _ _ h).deriv
  field_simp
  ring

theorem second_price (w : Range n T) (ha : a+2 ≤ n) (hb : b+2 ≤ n) :
    T^2*deriv (deriv (P (a+2) (b+2))) T ≤ (n:ℝ)^2/36 * P (a+2) (b+2) T := by
  have ht := w.pos
  have he := (first_price w (a:=a) (b:=b) (by omega) (by omega))
  have hp := (step_bound w (by omega : a+1 ≤ n+3) (by omega : b+1 ≤ n+3)).1
  have hr := pair w (by omega : a+1 < n+3) (by omega : b+1 < n+3)
  rw [(P_second a b ht).deriv,mul_sub,mul_div_cancel₀ _ (by positivity)]
  refine (sub_le_self _ (by positivity)).trans ?_
  refine (mul_le_mul (scale_ratio w ha hb).2 he.2 he.1 (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg (n:ℝ))]
end
end HeatKernel.FirstFoot.EarlyPeak
