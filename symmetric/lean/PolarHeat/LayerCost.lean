/-
Additivity of the linear cost across a level and the exact quadratic correction.
-/
import PolarHeat.LayerSeparation

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

namespace Weights
variable (h : Weights r m e R)
include h

lemma pair_linear (hs : Above e s y) :
    linear (projection e (omega r e s + y)) =
      linear (projection e (omega r e s)) + linear (projection e y) := by
  have he (i) : projection e (omega r e s + y) i =
      projection e (omega r e s) i + projection e y i := inner_add_right ..
  rw [linear,linear,linear,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [he,he,add_sub_add_comm,h.omega_coord,h.omega_coord,sub_sub_sub_cancel_right]
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi,hj]
  · have hh := hs _ hi _ hj
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith : 0 ≤ projection e y i - projection e y j)]
  have hh := hs _ hj _ hi
  rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith : projection e y i - projection e y j ≤ 0)]
  ring

lemma split (hs : Above e s y) : r * energy R (omega r e s + y) =
    r * energy R (omega r e s) + r * energy R y + 2 * (r * ⟪omega r e s,y⟫) := by
  have hp : 2 * (n:ℝ) ≠ 0 := by have := h.size;positivity
  simp only [h.formula,h.scale,mul_div_cancel_left₀ _ hp,h.pair_linear hs,norm_add_sq_real]
  ring

end Weights
end
end PolarHeat.TypeA
