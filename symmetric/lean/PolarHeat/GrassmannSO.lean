/-
SO(9) as a topological group.
-/
import PolarHeat.GrassmannFrobenius
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

attribute [local instance] frobenius

abbrev SO := ↥(specialOrthogonalGroup Nine ℝ)

theorem so_mem (g : SO) : (g.val)ᵀ * g.val = 1 :=
  (mem_orthogonalGroup_iff' _ _).mp ((mem_specialOrthogonalGroup_iff.mp g.property).1)

scoped instance soGroup : IsTopologicalGroup SO where
  continuous_inv := by
    have he : Continuous (fun g : SO => (g.val)ᴴ) :=
      (continuous_subtype_val : Continuous fun g : SO => g.val).matrix_conjTranspose
    exact he.subtype_mk (fun g => (g⁻¹).property)

end
end PolarHeat.Grassmann
