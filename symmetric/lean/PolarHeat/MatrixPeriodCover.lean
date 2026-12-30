/-
Every finite-index intermediate lattice of an intrinsic matrix presentation gives a compact symmetric Riemannian cover.
-/
import PolarHeat.RiemannianRealization
import PolarHeat.PeriodCover
import PolarHeat.RealizedMetricRoots
import PolarHeat.RootInvariance

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

theorem lattice_cover (s : Symmetric E X) {Q : Submodule ℤ F} {ι : Type} [Finite ι] {W : ι → F}
    (lo : corootSpan ((R.pair h x).roots hf) ≤ Q)
    (tr : Transversal ((R.pair h x).periods hf) Q W) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace E Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)) (p : Y → X),
      Symmetric E Y ∧ SmoothCover E p ∧
        Nonempty (FlatLift p (fun v : F => R.Exp h x v) (R.s x) Q) := by
  let M := R.pair h x
  let q := R.orbit h x
  let g := R.metricRoots h x hf
  haveI : DiscreteTopology (M.periods hf) := g.discrete
  haveI : IsZLattice ℝ (M.periods hf) := g.full
  obtain ⟨Y,_,_,_,_,p,⟨d⟩⟩ := q.realizes hf lo tr
  have he : (q.move M.S : X → X) = R.s x := by
    funext z
    apply h.inj
    exact (q.action M.symmetry z).trans (R.S_apply h x z)
  change FlatLift p (fun v : F => R.Exp h x v) (q.move M.S) Q at d
  rw [he] at d
  have hi : R.Exp h x ((0:F):TangentSpace 𝓘(ℝ,E) x) = x := R.Exp_zero h x
  have ha : FlatLift p (fun v : F => R.Exp h x v)
      (R.s (R.Exp h x ((0:F):TangentSpace 𝓘(ℝ,E) x))) Q := by rwa [hi]
  have hr := Pullback.realize E s R ha
  simp only [hi] at hr
  exact hr
end Reflections

end
end PolarHeat.Riemann
