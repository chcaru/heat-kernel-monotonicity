/-
The two infima give the same change of scale as the tangent norms.
-/
import PolarHeat.HomotheticDistance

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace PolarHeat.Riemann
noncomputable section

namespace Homothety

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [g : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {c : ℝ}

variable [IsManifold 𝓘(ℝ,E) ∞ X]
    [gs : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [ConnectedSpace X] [IsRiemannianManifold 𝓘(ℝ,E) X]

omit [FiniteDimensional ℝ E]

omit [ConnectedSpace X] in
lemma enlarged (hc : 0 < c) (x y : X) :
    distance (changed (g:=g) hc) x y = ENNReal.ofReal c * edist x y :=
  (multiply hc (gauge E X) (changed (g:=g) hc) (scale (g:=g) hc) x y).trans
    (congrArg (ENNReal.ofReal c * ·) (IsRiemannianManifold.out x y).symm)

theorem dist_scale (hc : 0 < c) (x y : X) :
    @dist X (resized (g:=g) hc).toDist x y = c * dist x y := by
  change (distance (changed (g:=g) hc) x y).toReal = _
  rw [enlarged (g:=g) hc,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,← dist_edist]

end Homothety

end
end PolarHeat.Riemann
