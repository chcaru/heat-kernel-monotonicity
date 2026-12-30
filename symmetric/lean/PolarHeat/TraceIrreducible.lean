/-
Irreducibility under the special orthogonal group over the reals.
-/
import PolarHeat.TraceSpanning
import PolarHeat.TraceDimension

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {A B D : G} {i j a b : Nine} {M : Submodule ℝ G}

theorem trace_irreducible (h : Closed M) : M = ⊥ ∨ M = zeroTrace := by
  by_cases e : M = ⊥
  · exact Or.inl e
  right
  refine le_antisymm h.1 fun A ha => ?_
  have u : ∑ i, ∑ j, A i j • basic i j ∈ M :=
    M.sum_mem fun i _ => M.sum_mem fun j _ => M.smul_mem _ (h.basic_mem e _ _)
  have hw := M.smul_mem (2:ℝ)⁻¹ u
  rwa [basic_sum ha,← two_smul ℝ A,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at hw

end
end PolarHeat.Grassmann
