/-
Construct a usual heat kernel on the oriented three-plane space, including finiteness and late failure.
-/
import PolarHeat.GrassmannOrientedExistence
import PolarHeat.IntrinsicSignedTests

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

def Occurs (s : ℕ) (G : ℝ → plane s → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace (odd s) Y)
    (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,odd s) y)) (q : Form s Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (μ : Measure Y) (K : ℝ → Y → Y → ℝ),
    Symmetric (odd s) Y ∧ SimplyConnectedSpace Y ∧ Irreducible Y ∧ Covers q ∧ Oriented q ∧
    HeatKernel (odd s) μ K ∧ {t | Good K t}.Finite ∧ FixedRise K ∧
    G = fun t x => K t (q.expo 0) (q.expo (q.J.axis x))

theorem occurs (hs : 0 < s) : ∃ G, Occurs s G := by
  obtain ⟨Y,d,e,f,q,m,c,h,b,a⟩ := exists_oriented hs
  letI := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  obtain ⟨μ,K,k⟩ := m.kernel.1
  obtain ⟨hf,hr⟩ := (q.signed_classification m k (family hs)).2 (negative hs)
  exact ⟨_,Y,d,e,f,q,borel Y,inferInstance,μ,K,m,c,h,b,a,k,hf,hr,rfl⟩

end Flat

end
end PolarHeat.ThreePlane
