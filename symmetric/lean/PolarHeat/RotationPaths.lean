/-
Each pair of reflecting hyperplanes can be continuously moved to a coincident pair.
-/
import PolarHeat.HyperplaneRotations
import Mathlib.Analysis.Normed.Module.Connected

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

lemma pair_same (w : Normal ι) : pair w w = 1 := by
  apply Subtype.ext
  change matrix (mirror w.val * mirror w.val) = 1
  rw [mirror,Submodule.reflection_mul_reflection,mat_one]

lemma pair_joined (h : 1 < Fintype.card ι) (v w : Normal ι) :
    _root_.Joined (1:SO ι) (pair v w) := by
  have he : 1 < Module.finrank ℝ (Vec ι) := by simpa [Vec] using h
  have hp : IsPathConnected ({0}ᶜ : Set (Vec ι)) :=
    isPathConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank he) _
  haveI : PathConnectedSpace (Normal ι) := isPathConnected_iff_pathConnectedSpace.mp hp
  rw [← pair_same w]
  exact ⟨(PathConnectedSpace.joined w v).somePath.map (pair_cont w)⟩

end
end PolarHeat.RotationGroup
