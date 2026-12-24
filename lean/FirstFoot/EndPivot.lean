/-
Remove the lower derivatives caused by the Gaussian at the repeated zero turn.
-/
import FirstFoot.EndNear

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

def adjusted (σ : ℕ) (t x : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun k => moment σ k 0 t x
  | 1 => lowering t (adjusted σ t x 0)
  | r+2 => lowering t (adjusted σ t x (r+1)) +
      (2*t*((r:ℝ)+1)) • adjusted σ t x r

theorem adjusted_succ (σ : ℕ) (t x : ℝ) (r : ℕ) :
    adjusted σ t x (r+1) =
      lowering t (adjusted σ t x r) + (2*t*(r:ℝ)) • adjusted σ t x (r-1) := by
  cases r with
  | zero => simp [adjusted]
  | succ r => rw [adjusted,Nat.cast_succ,Nat.add_sub_cancel]

theorem eliminate (σ : ℕ) (t x : ℝ) (r : ℕ) (L : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (h : ∀ i, i < r → L (column σ 0 t x i) = 0) :
    L (column σ 0 t x r) = L (adjusted σ t x r) := by
  induction r using Nat.strong_induction_on generalizing L with
  | h r ih =>
    cases r with
    | zero => rfl
    | succ r =>
      have he : L (adjusted σ t x (r-1)) = 0 := by
        rw [← ih (r-1) (by omega) L (fun i hi => h i (by omega))]
        exact h _ (by omega)
      rw [lower_column,map_add,map_smul,h r (by omega),smul_zero,add_zero,adjusted_succ,
        map_add,map_smul,he,smul_zero,add_zero]
      apply ih r (by omega) (L.comp (lowering t))
      intro i hi
      have hh := h (i+1) (by omega)
      rw [lower_column,map_add,map_smul,h i (by omega),smul_zero,add_zero] at hh
      exact hh

def pivot (r k : ℕ) : ℝ := if k = r then r.factorial else 0

theorem forward (r k : ℕ) : (k:ℝ) * pivot r (k-1) = pivot (r+1) k := by
  cases k with
  | zero => simp [pivot]
  | succ k =>
    by_cases h : k = r
    · subst k
      simp [pivot,Nat.factorial_succ]
    simp [pivot,h]

theorem backward (r k : ℕ) : pivot r (k+1) = r * pivot (r-1) k := by
  cases r with
  | zero => simp [pivot]
  | succ r =>
    by_cases h : k = r
    · subst k
      simp [pivot,Nat.factorial_succ]
    simp [pivot,h]

end Terminal

end
end HeatKernel.FirstFoot
