/-
The logarithmic slope is eventually positive at short times, with its precise first-order coefficient on the actual frame curve.
-/
import PolarHeat.CancellationAngles

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [ConnectedSpace X] [IsRiemannianManifold 𝓘(ℝ,E) X]

open ThreePlane IsolatedSymmetry Levi Real
open scoped Matrix.Norms.Frobenius
attribute [local instance] RotationGroup.euclidean

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {u : ℝ → X → ℝ} {D : Connection E X}

open ThreePlane.Flat ClassicalType

theorem explicit_slope {P : Ordered 2 → X} (a : Framed (π^2) P)
    (hc : IsLevi D) (v : ProbabilityVolume E μ)
    (g : PointHeat D μ (P (ordered 0)) u) :
    let A := fun v : ℝ => P (ordered (ThreePlane.axes 2
      (fun i => π * if i = 0 then 2/3-v else 1/3+v)))
    let c := 405/4 - 27*√3/4*π - 6*π^2
    0 < c ∧
      Tendsto (fun t => deriv (fun v : ℝ => log (u t (A v))) 0 / t) (𝓝[>] (0:ℝ)) (𝓝 c) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < deriv (fun v : ℝ => log (u t (A v))) 0 := by
  rw [← base_frame] at g
  obtain ⟨hp,hl⟩ := framed_slope a hc v g
  simp_rw [cancelling_line] at hl
  refine ⟨hp,hl,?_⟩
  filter_upwards [self_mem_nhdsWithin,hl.eventually (lt_mem_nhds hp)] with t ht he
  exact (div_pos_iff_of_pos_right ht).mp he

end
end PolarHeat.Riemann
