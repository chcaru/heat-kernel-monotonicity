/-
Integer pairings ensure that a shortest member among ties already lies in the zero cell.
-/
import PolarHeat.MinimumNearest

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H Q : Submodule ℤ V} {z ξ : V}

variable {x y w : V}

theorem nearest_descent (hx : InCell Q x) (hy : Nearest Q (x-z) y)
    (hm : ∀ w, Nearest Q (x-z) w → ‖z+y‖^2 ≤ ‖z+w‖^2)
    (hw : w ∈ Q) (hn : ∃ n : ℤ, 2 * ⟪z+y,w⟫ = n * ‖w‖ ^ 2) :
    2 * ⟪z+y,w⟫ ≤ ‖w‖ ^ 2 := by
  by_contra! hb
  obtain ⟨n,hn⟩ := hn
  have h₁ : 1 < (n : ℝ) := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg ‖w‖)]
  have h₂ : (2 : ℝ) ≤ n := by
    have h₃ : (1:ℤ) < n := by exact_mod_cast h₁
    exact_mod_cast (show (2:ℤ) ≤ n by omega)
  have he : ‖x-z-(y-w)‖ ≤ ‖x-z-y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      show x-z-(y-w) = (x-(z+y))+w by abel,← sub_sub x z y, norm_add_sq_real]
    rw [← sub_add_eq_sub_sub,inner_sub_left]
    linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖w‖),cell_iff.mp hx w hw]
  have ht := hm (y-w) ⟨Q.sub_mem hy.1 hw,fun u hu => he.trans (hy.2 _ hu)⟩
  rw [← add_sub_assoc,norm_sub_sq_real] at ht
  linarith
end
end PolarHeat
