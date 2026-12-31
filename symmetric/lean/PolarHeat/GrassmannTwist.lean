/-
The concrete compact orbit and its horizontal representation by rectangular matrices.
-/
import PolarHeat.GrassmannTwistMatrix
import PolarHeat.GrassmannMatrixTriple

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

theorem negative (s : ℕ) (v : Alg (Index s)) :
    Twist.conjugate (pole s) v.val = -v.val ↔ v.val ∈ odd s := by
  constructor
  · intro hv
    exact ⟨_,(block_of_odd (skew_transpose v) hv).symm⟩
  rintro ⟨X,hx⟩
  rw [← hx]
  exact conjugate_block _

def reflectionOrbit (s : ℕ) : Twist (odd s) :=
  (mirror s).realize (skewed s) (negative s)

def embed (s : ℕ) : Tangent s ≃ₗ[ℝ] odd s :=
  LinearEquiv.ofInjective (blockMap s) block_inj

lemma embed_val (X : Tangent s) : (embed s X).val = block X := rfl

abbrev basisVector (p : Row s) (i : Fin 3) := embed s (single p i 1)

lemma basisVector_val (p : Row s) (i : Fin 3) : (basisVector p i).val = horizontal p i :=
  block_single p i

end
end PolarHeat.ThreePlane
