/-
Cartan embedding attached to an involution of SO. The tangent space is its negative eigenspace.
-/
import PolarHeat.SubrotationExp
import PolarHeat.ConnectedRotations
import PolarHeat.RotationGeodesic

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological

structure Twist (S : Submodule ℝ (Mat ι)) where
  σ : SO ι ≃* SO ι
  twice : Function.Involutive σ
  continuous : Continuous σ
  θ : Alg ι →L[ℝ] Alg ι
  exp_map : ∀ u, σ (expo u) = expo (θ u)
  skewed : S ≤ skew ι
  minus : ∀ v : Alg ι, θ v = -v ↔ v.val ∈ S

namespace Twist
variable {r : Twist S}

def orbit (r : Twist S) : Set (SO ι) := Set.range (fun x => x * (r.σ x)⁻¹)
abbrev Space (r : Twist S) := ↥r.orbit

def origin (r : Twist S) : r.Space := ⟨1,1,by simp⟩

lemma image (r : Twist S) (x : SO ι) : x * (r.σ x)⁻¹ ∈ r.orbit := ⟨x,rfl⟩

theorem inverse (y : r.Space) : r.σ y.val = y.val⁻¹ := by
  obtain ⟨x,hx⟩ := y.property
  rw [← hx,map_mul,map_inv,r.twice, _root_.mul_inv_rev,inv_inv]

lemma path_cont (r : Twist S) : Continuous (fun x => x * (r.σ x)⁻¹) := by
  haveI : IsTopologicalGroup (SO ι) := rotations_topological
  exact continuous_id.mul r.continuous.inv

theorem compact (r : Twist S) : CompactSpace r.Space := by
  haveI : CompactSpace (SO ι) := rotations_compact
  exact isCompact_iff_compactSpace.mp (isCompact_range r.path_cont)

theorem connected (r : Twist S) [ConnectedSpace (SO ι)] : ConnectedSpace r.Space :=
  isConnected_iff_connectedSpace.mp (isConnected_range r.path_cont)

end Twist

end
end PolarHeat.RotationGroup
