/-
An eigenspace of the symmetric average is invariant, so the operator is scalar.
-/
import PolarHeat.GrassmannCommute
import Mathlib.Analysis.InnerProductSpace.Spectrum

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

open InnerProductSpace Module
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Orbit
variable (p : Orbit V)

theorem scalar (hn : 0 < finrank ℝ V) :
    ∃ c : ℝ, ∀ v, p.average v = c • v := by
  let i := (⟨0,hn⟩ : Fin (finrank ℝ V))
  let c := p.symmetric.eigenvalues rfl i
  let W := Module.End.eigenspace p.average.toLinearMap c
  have h : ∀ v, v ∈ W ↔ p.average v = c • v := fun _ => Module.End.mem_eigenspace_iff
  have hw : ∀ g, ∀ v ∈ W, p.act g v ∈ W := by
    intro g v hv
    rw [h,← p.commute,(h v).mp hv,map_smul]
  rcases p.irreducible W hw with e|e
  · have hv := (h _).mpr (p.symmetric.apply_eigenvectorBasis rfl i)
    rw [e] at hv
    exact False.elim (((p.symmetric.eigenvectorBasis rfl).orthonormal.ne_zero i)
      hv)
  · exact ⟨c,fun v => (h v).mp (e.symm ▸ Submodule.mem_top)⟩

end Orbit

end
end PolarHeat.Grassmann
