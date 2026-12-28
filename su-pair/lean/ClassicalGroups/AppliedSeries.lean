/-
Interpret an integer first-order operator on the whole exponential polynomial.
-/
import ClassicalGroups.PriceBounds

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

def series (ps : Rows) (x : ℝ) := stack x ps

theorem wave_stack (ps : Rows) (T : ℝ) : waves (-2) T ps = stack T ps := by
  induction ps with
  | nil => simp [waves,stack]
  | cons p ps ih => rw [waves,stack,ih]

theorem series_diff (ps : Rows) (x : ℝ) :
    HasDerivAt (series ps) (stack x (liftRows (-2) 0 ps)) x := by
  have h := derivative_wave (-2) 0 ps x
  rw [show wave ((-2:ℤ):ℝ) ps = series ps by
    ext t; simp [wave,series,wave_stack]] at h
  simpa [wave_stack] using h

theorem diff_series (ps : Rows) : Differentiable ℝ (series ps) := fun t =>
  (series_diff ps t).differentiableAt

theorem diff_twice (ps : Rows) : Differentiable ℝ (deriv (series ps)) := by
  rw [show deriv (series ps) = series (liftRows (-2) 0 ps) from
    funext (fun t => (series_diff ps t).deriv)]
  exact diff_series _

theorem estimated_diff (m h : ℕ) (cs : Rows) :
    Differentiable ℝ (estimate m h cs) ∧ Differentiable ℝ (deriv (estimate m h cs)) := by
  have he : estimate m h cs = fun x => ((-1:ℝ)^m*series cs x) / weight m h := rfl
  rw [he]
  refine ⟨((diff_series cs).const_mul _).div_const _,?_⟩
  have hh : deriv (fun x => ((-1:ℝ)^m*series cs x) / weight m h) =
      fun x => ((-1:ℝ)^m*deriv (series cs) x)/weight m h := by
    ext x;rw [deriv_div_const,deriv_const_mul_field]
  rw [hh]
  exact ((diff_twice cs).const_mul _).div_const _

theorem apply_rows (x A D : ℝ) (f : ℤ → Coeffs → Coeffs)
    (hf : ∀ a p, atReal x (f a p) = A*atReal x p + D*atReal x (applyD a p)) (ps : Rows) :
    series (operate f 0 ps) x = A*series ps x + D*deriv (series ps) x := by
  have he (a : ℤ) (cs : Rows) :
      stack x (operate f a cs) = A*stack x cs + D*stack x (liftRows (-2) a cs) := by
    induction cs generalizing a with
    | nil => simp [stack,operate,liftRows]
    | cons p ps ih =>
      rw [operate,liftRows,stack,stack,stack,hf,ih,sub_eq_add_neg]
      ring
  rw [series,(series_diff ..).deriv,series,he]

theorem apply_scale (z : ℤ) (ps : Rows) (x : ℝ) :
    series (operate (fun _ => times z) 0 ps) x = z*series ps x := by
  simpa using apply_rows x z 0 (fun _ => times z) (fun _ _ => by simp [at_times]) ps

theorem apply_deduct (z : ℤ) (ps : Rows) (x : ℝ) :
    series (deduct z ps) x = series ps x - z := by
  cases ps <;> simp [series,deduct,stack,atReal,at_plus]
  ring
end
end HeatKernel.FirstFoot.CentralCheck
