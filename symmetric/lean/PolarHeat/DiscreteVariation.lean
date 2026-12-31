/-
Scalar variation bounds along the grid, in either time direction.
-/
import PolarHeat.ImplicitTrajectory

open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

namespace Scheme
variable {l : StrongDual ℝ V} (a : Scheme G l) {m n : ℕ} {s t : ℝ}

lemma increments (f : ℕ → ℝ) (C : ℝ)
    (h : ∀ i, m ≤ i → i < n → |f (i+1)-f i| ≤ C) (e : m ≤ n) :
    |f n - f m| ≤ ((n:ℝ)-m) * C := by
  induction n, e using Nat.le_induction with
  | base => simp
  | succ n e ih =>
    have h₁ := h n e (Nat.lt_succ_self _)
    have h₂ := ih fun i hi hi' => h i hi (Nat.lt_succ_of_lt hi')
    apply (abs_sub_le (f (n+1)) (f n) (f m)).trans
    push_cast
    linarith

lemma value (h : ℝ) (n : ℕ) (v : V) : |a.atStep h n v| ≤ ‖l‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact ((a.atStep h n).le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (a.bound h n) (norm_nonneg _))

lemma osc (hh : 0 < h) (u : D) (m n : ℕ) :
    |a.atStep h n u.val - a.atStep h m u.val| ≤ |(n:ℝ)-m| * h * (‖l‖ * ‖G u‖) := by
  have b (i : ℕ) : |a.atStep h (i+1) u.val - a.atStep h i u.val| ≤ h * (‖l‖ * ‖G u‖) := by
    rw [a.law hh,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (a.value h _ _) hh.le
  rw [mul_assoc]
  rcases le_total m n with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr e))]
    exact increments (fun i => a.atStep h i u.val) _ (fun i _ _ => b i) e
  rw [abs_sub_comm,abs_sub_comm (n:ℝ),abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr e))]
  exact increments (fun i => a.atStep h i u.val) _ (fun i _ _ => b i) e

end Scheme

end
end PolarHeat.Riemann.Diffusion
