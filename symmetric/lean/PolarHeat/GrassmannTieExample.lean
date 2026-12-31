/-
The complete tied layer on the oriented Grassmannian of three-planes in nine dimensions.
-/
import PolarHeat.GrassmannHeatExistence
import PolarHeat.IntrinsicCyclic
import PolarHeat.TieDerivative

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

open ClassicalType.Band Harmonic

theorem tie_example : ∃ G, Occurs 3 G ∧
    let f := axis 3
    let r := size
    ∃ (τ : Type) (D : Spectrum (plane 3) τ),
      (∀ t, 0 < t → ∀ v, G t v = D.profile t v) ∧
      D.First (Harmonic.rate (ClassicalType.minimum 2 r 1 3)) ∧
      D.layer (Harmonic.rate (ClassicalType.minimum 2 r 1 3)) =
        (84:ℝ) • Band.product (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) +
        (44:ℝ) • unitVector (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) ∧
      HasDerivAt (fun v => D.layer (Harmonic.rate (ClassicalType.minimum 2 r 1 3))
        (track f 1 2 v)) ((63-66)*Real.pi*√3/2) (1/3) := by
  obtain ⟨G,h⟩ := occurs (s:=3) (by decide)
  refine ⟨G,h,?_⟩
  obtain ⟨Y,_,_,_,q,_,_,μ,K,m,c,_,_,_,k,_,_,rfl⟩ := h
  have hh : ClassicalType.Family size 3 0 1 (axis 3) (factors 3) := by
    simpa using family (s:=3) (by decide)
  haveI := m.compact
  obtain ⟨g,_⟩ := q.presentation m
  haveI := g.discrete
  haveI := g.full
  obtain ⟨τ,D,law,h₀,hp⟩ := q.bands m k
  exact ⟨τ,D,hp,law.first (weights hh).attained.lower,
    grassmannian_level hh law h₀,tied_derivative hh law h₀⟩

end Flat

end
end PolarHeat.ThreePlane
