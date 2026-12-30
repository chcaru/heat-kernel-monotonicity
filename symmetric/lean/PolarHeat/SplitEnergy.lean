/-
The equality case of the weighted squared-distance inequality for unequal time steps.
-/
import PolarHeat.GaussianSandwich

open Filter Metric
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section
open Real
namespace Gradient

variable {X : Type} [MetricSpace X] {a x y z : X} {c : ℝ → X}
    {r s B A R C ε t : ℝ} {L : X → ℝ}

def cost (r s : ℝ) (a x z : X) := dist a z ^ 2 / r + dist z x ^ 2 / s

lemma identity (hr : 0 < r) (hs : 0 < s) (e : r+s = 1) (a x z : X) :
    cost r s a x z = (dist a z + dist z x)^2 +
      (s * dist a z - r * dist z x)^2 / (r*s) := by
  unfold cost
  field_simp
  linear_combination -(s * dist a z ^ 2 + r * dist z x ^ 2) * e

lemma lower (hr : 0 < r) (hs : 0 < s) (e : r+s = 1) (a x z : X) :
    dist a x^2 ≤ cost r s a x z := by
  rw [identity hr hs e]
  exact (pow_le_pow_left₀ dist_nonneg (dist_triangle a z x) 2).trans
    (le_add_of_nonneg_right (by positivity))

lemma endpoint (hr : 0 < r) (hs : 0 < s) (e : r+s = 1)
    (h : cost r s a x z = dist a x^2) : dist z x = s * dist a x := by
  rw [identity hr hs e] at h
  have h₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle a z x) 2
  have hz : (s * dist a z - r * dist z x)^2 / (r*s) = 0 :=
    le_antisymm (by linarith) (by positivity)
  have h₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((div_eq_zero_iff.mp hz).resolve_right (by positivity)))
  have h₃ : dist a z + dist z x = dist a x := by
    rw [hz,add_zero] at h
    exact (sq_eq_sq₀ (by positivity) dist_nonneg).mp h
  rw [← h₃]
  linear_combination -h₂ - dist z x * e
end Gradient
end
end PolarHeat.Riemann
