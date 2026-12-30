/-
Away from a discrete set of levels the reciprocal multipliers are uniformly bounded.
-/
import PolarHeat.HilbertMultiplier

open Filter Finset
open scoped Topology InnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Submodule ℂ H} {S : ℝ → Submodule ℂ H}
    {x y u v : H} {s t : ℝ} {z : ℂ}

/-- The nonempty levels are locally finite in the stronger sublevel sense. -/
def DiscreteLevels (S : ℝ → Submodule ℂ H) :=
  ∀ B : ℝ, {t : ℝ | S t ≠ ⊥ ∧ t ≤ B}.Finite

lemma DiscreteLevels.bound (h : DiscreteLevels S) (z : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, S t ≠ ⊥ → ‖((t:ℂ) - z)⁻¹‖ ≤ C := by
  obtain ⟨B,hB⟩ := ((h (‖z‖+1)).image (fun t : ℝ => ‖((t:ℂ)-z)⁻¹‖)).bddAbove
  refine ⟨max B 1,lt_of_lt_of_le one_pos (le_max_right ..),?_⟩
  intro t ht
  rcases le_or_gt t (‖z‖+1) with h|h
  · exact (hB (Set.mem_image_of_mem _ ⟨ht,h⟩)).trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  rw [norm_inv]
  apply inv_le_one_of_one_le₀
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [Complex.norm_real,Real.norm_of_nonneg (by linarith [norm_nonneg z] : 0 ≤ t)]
  linarith

namespace Diagonal
variable (d : Diagonal J S)
include d

omit d in
lemma shifted (h : (x,y + z • x) ∈ MatrixGraph J S) (hu : u ∈ S t) :
    ((t:ℂ)-z) * ⟪u,x⟫_ℂ = ⟪u,y⟫_ℂ := by
  have he := h.2.2 t u hu
  dsimp only at he
  rw [inner_add_right,inner_smul_right] at he
  rw [sub_mul,← he,add_sub_cancel_right]

lemma shifted_unique (he : ∀ t, S t ≠ ⊥ → (t:ℂ) ≠ z)
    (h : (x,y + z • x) ∈ MatrixGraph J S) (k : (v,y + z • v) ∈ MatrixGraph J S) :
    x = v := by
  apply d.ext h.1 k.1
  intro t u hu
  by_cases ht : S t = ⊥
  · rw [ht,Submodule.mem_bot] at hu
    simp [hu]
  exact mul_left_cancel₀ (sub_ne_zero.mpr (he t ht)) ((shifted h hu).trans (shifted k hu).symm)

end Diagonal

end
end PolarHeat.Harmonic
