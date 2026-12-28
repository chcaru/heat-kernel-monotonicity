/-
A discrete maximum principle on the half-line and the strict variance bound at every size.
-/
import ClassicalGroups.VarianceCurvature

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


theorem lower (ht : 0 < t) (n : ℕ) : -π^2 < margin t n := by
  cases n with
  | zero => simp [margin,deficit_zero ht]; positivity
  | succ n =>
    by_contra! h
    have hh := mul_le_mul (show 2*π^2 ≤ π^2-margin t (n+1) by linarith)
      (show 2*deficit t (n+1) ≤ deficit t n+deficit t (n+2)+2*deficit t (n+1)
        by linarith [deficit_nn ht n,deficit_nn ht (n+2)])
      (by linarith [deficit_nn ht (n+1)]) (by linarith [sq_nonneg π])
    linarith [recurrence ht n]

theorem bent (ht : 0 < t) (n : ℕ) (h : margin t (n+1) ≤ 0) :
    margin t n + margin t (n+2) < 2*margin t (n+1) := by
  have hp := mul_nonneg (neg_nonneg.mpr h) (show 0 ≤
    deficit t n+deficit t (n+2)+2*deficit t (n+1) by
    linarith [deficit_nn ht n,deficit_nn ht (n+2),deficit_nn ht (n+1)])
  have he : deficit t n + deficit t (n+2) < 2*deficit t (n+1) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg π)
    linarith only [hp,recurrence ht n]
  unfold margin
  push_cast
  linarith

theorem positive (ht : 0 < t) (n : ℕ) : 0 < margin t n := by
  induction n with
  | zero => simp [margin,deficit_zero ht]; positivity
  | succ n ih =>
    by_contra! he
    let d := margin t n - margin t (n+1)
    have hd : 0 < d := by unfold d; linarith
    have h (i : ℕ) : margin t (n+i+1) ≤ -(i:ℝ)*d ∧
        margin t (n+i+1) ≤ margin t (n+i) - d := by
      induction i with
      | zero => simp [he,d]
      | succ i hi =>
        have hh := bent ht (n+i) (hi.1.trans (by rw [neg_mul];exact neg_nonpos.mpr (by positivity)))
        simp only [← add_assoc,Nat.cast_succ]
        constructor <;> linarith
    obtain ⟨i,hi⟩ := exists_nat_gt (π^2/d)
    rw [div_lt_iff₀ hd] at hi
    linarith [(h i).1,lower ht (n+i+1)]

/-- The variance uses the full centered sum S and the normalized discrete
Gaussian law with squared Vandermonde. There is no size or time cutoff. -/
theorem symmetric_variance (hn : 0 < n) (ht : 0 < t) :
    HasSum (law (n:=n) t 0) 1 ∧ (∀ m : Config n, 0 ≤ law t 0 m) ∧
    HasSum (fun m : Config n => law t 0 m * (S 0 m - mean n t 0)^2) (variance n t 0) ∧
    0 < variance n t 0 ∧ variance n t 0 < min ((n:ℝ)/(2*t)) (π^2/(4*t^2)) := by
  rw [variance_eq _ ht]
  refine ⟨law_sum _ ht _,law_pos ht _,centered _ ht _,?_,lt_min ?_ ?_⟩
  · cases n with
    | zero => omega
    | succ n => exact R_pos ht n _
  · have he := deficit_pos hn ht
    rw [deficit,J,iteratedDeriv_succ,iteratedDeriv_one,L_second ht] at he
    rw [lt_div_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith
  have he := positive ht n
  rw [margin_eq ht] at he
  rw [lt_div_iff₀ (by positivity)]
  linarith
end
end HeatKernel.FirstFoot.Ensemble
