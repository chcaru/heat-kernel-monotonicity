/-
The integer period quotient has strictly decreasing heat at every positive time.
-/
import PolarHeat.GrassmannHeatExistence

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

open Riemann MeasureTheory
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {Y Z : Type} [MetricSpace Y] [ChartedSpace (odd s) Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,odd s) y)]

theorem ordinary (hs : 0 < s) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (odd s) X)
      (_ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,odd s) x))
      (a : X ≃ (reflectionOrbit s).Space) (q : Restricted (odd s) X (factors s) (cube (axis s)))
      (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X) (K : ℝ → X → X → ℝ),
      Twist.Model (reflectionOrbit s) a ∧ Symmetric (odd s) X ∧ Irreducible X ∧
      (∀ x, Twist.read a (q.expo (q.J.axis x)) = exp x.val.val) ∧
      HeatKernel (odd s) μ K ∧ Strict K := by
  obtain ⟨X,d,e,f,a,m,g,q,h⟩ := realization hs
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,K,k⟩ := g.kernel.1
  have z := (q.signed_classification g k (family hs)).1
  have hz : ClassicalType.Listed (axis s) s 0 (cube (axis s)) := Or.inr (Or.inr rfl)
  exact ⟨X,d,e,f,a,q,borel X,inferInstance,μ,K,m,g,q.irreducible g (connected hs),
    h,k,(List.TFAE.out z 2 1).mp hz⟩

end Flat

end
end PolarHeat.ThreePlane
