/-
A two-sided Taylor estimate holds with any approximating test.
-/
import PolarHeat.ApproximateGenerator

open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

namespace Scheme
variable {l : StrongDual ℝ V} (a : Scheme G l) {m n : ℕ} {s t : ℝ}

theorem increment (hh : 0 < h) (u w : D) (n m : ℕ) :
    |a.atStep h n u.val - a.atStep h m u.val -
        ((n:ℝ)*h-m*h) * a.atStep h m (G u)| ≤
      |(n:ℝ)*h-m*h| * (‖l‖ * (2 * ‖G u-w.val‖ + |(n:ℝ)*h-m*h| * ‖G w‖)) := by
  rw [← sub_mul,abs_mul,abs_of_pos hh,mul_assoc |(n:ℝ)-m| h]
  rw [show a.atStep h n u.val - a.atStep h m u.val - ((n:ℝ)-m) * h * a.atStep h m (G u) =
    (a.atStep h n u.val - n*h*a.atStep h m (G u)) -
    (a.atStep h m u.val - m*h*a.atStep h m (G u)) by ring]
  have hc : |(m:ℝ)-m| ≤ |(n:ℝ)-m| := by simp
  rcases le_total m n with e|e
  · have h₁ := a.change_bound hh u w e le_rfl hc m rfl
    rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr e))] at h₁ ⊢
  rw [abs_sub_comm]
  have h₂ := a.change_bound hh u w e hc le_rfl m rfl
  rw [abs_sub_comm (n:ℝ),abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr e))] at h₂ ⊢
  exact h₂

end Scheme

end
end PolarHeat.Riemann.Diffusion
