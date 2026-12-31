/-
Construct the simply connected covering with the specified lift of the diagonal rotations.
-/
import PolarHeat.GrassmannTwoSheets
import PolarHeat.UniversalCoroot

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

abbrev Form (s : ℕ) (Y : Type) [MetricSpace Y] [ChartedSpace (odd s) Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,odd s) y)] :=
  Restricted (odd s) Y (factors s) (even (axis s))

def Covers (q : Form s Y) : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (odd s) X)
    (_ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,odd s) x))
    (a : X ≃ (reflectionOrbit s).Space) (p : Y → X),
    Twist.Model (reflectionOrbit s) a ∧ Symmetric (odd s) X ∧ SmoothCover (odd s) p ∧
    (∀ x : X, Nonempty (Bool ≃ {y // p y = x})) ∧
    (∀ x, Twist.read a (p (q.expo (q.J.axis x))) = exp x.val.val)

theorem double_cover (hs : 0 < s) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace (odd s) Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,odd s) y)) (q : Form s Y),
      Symmetric (odd s) Y ∧ SimplyConnectedSpace Y ∧ Covers q := by
  obtain ⟨X,d,e,f,a,m,g,q,hq⟩ := realization hs
  have hl := lattice hs
  have ht := sheets hs
  rw [hl] at ht
  obtain ⟨Y,d',e',f',p,u,c,R,⟨l⟩⟩ := q.period_cover g hl.le ht
  obtain ⟨b,hb⟩ := q.lift_presentation c l
  haveI := b.simply_connected u hl.ge
  refine ⟨Y,d',e',f',b,u,inferInstance,X,d,e,f,a,p,m,g,c,two_sheets hs q g c.metric,?_⟩
  intro x
  have h : p (b.expo (b.J.axis x)) = q.expo (q.J.axis x) :=
    (congrArg p (congrFun hb x)).trans (l.projects x)
  rw [h,hq]

end Flat

end
end PolarHeat.ThreePlane
