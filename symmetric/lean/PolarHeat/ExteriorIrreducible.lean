/-
Absolute coordinate argument for irreducibility of the 84-dimensional real representation.
-/
import PolarHeat.ExteriorBasis
import Mathlib.LinearAlgebra.Dimension.Constructions

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {M : Submodule ℝ (J → ℝ)} {v : J → ℝ} {D : G} {S T : J}

theorem card_J : Fintype.card J = 84 := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  decide

theorem wedge_dimension : Module.finrank ℝ (J → ℝ) = 84 := by
  rw [Module.finrank_pi,card_J]

theorem wedge_irreducible (h : Stable M) : M = ⊥ ∨ M = ⊤ := by
  by_cases b : M = ⊥
  · exact Or.inl b
  right
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
  obtain ⟨S,hS⟩ := Function.ne_iff.mp hn
  refine eq_top_iff.mpr fun w _ => ?_
  have e : w = ∑ T, w T • (Pi.single T 1 : J → ℝ) := by
    ext U
    simp [Finset.sum_apply,Pi.single_apply]
  rw [e]
  exact M.sum_mem fun T _ => M.smul_mem _ (h.basis hv hS T)

end
end PolarHeat.Grassmann
