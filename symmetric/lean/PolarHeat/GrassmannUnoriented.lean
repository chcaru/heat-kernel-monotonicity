/-
A concrete compact symmetric presentation of the ordinary three-plane Grassmannian with all B₃ roots and periods.
-/
import PolarHeat.GrassmannRootModes
import PolarHeat.TwistedRealization

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

theorem parts (hs : 0 < s) : Twist.Parts (j s) (factors s) (spaces s) where
  skewed := skewed s
  simple := simple hs
  nonzero := nonzero s
  ranks := ranks s
  commute := commute
  mode := by
    rintro (p|⟨p,b⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact short_mode a p.1
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (long_mode s p.val.1 p.val.2 b))
  full := spans s

theorem realization (hs : 0 < s) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (odd s) X)
      (_ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,odd s) x))
      (a : X ≃ (reflectionOrbit s).Space), Twist.Model (reflectionOrbit s) a ∧
      Riemann.Symmetric (odd s) X ∧ ∃ q : Riemann.Restricted (odd s) X (factors s) (cube (axis s)),
        ∀ x, Twist.read a (q.expo (q.J.axis x)) = exp x.val.val :=
  Twist.realization (reflectionOrbit s) (by simp [Index,Row]; omega) (parts hs) _ (periods s)

end Flat

end
end PolarHeat.ThreePlane
