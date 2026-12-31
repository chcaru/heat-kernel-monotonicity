/-
Read the given frame by actual endpoints at its own pole, retaining the full parametrization.
-/
import PolarHeat.CurvatureRestricted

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

open Real PDE Module
attribute [local instance] tangentFinite JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {L : Submodule ℤ V}
    (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x)

include R h in
theorem axes_at_pole (q : CurvatureData E x A Q L) :
    ∃ p : Restricted E X Q L, p.expo 0 = x ∧
      ∀ v, Endpoint E x (A v) (p.expo (p.J.axis v)) := by
  let M := R.pair h x
  have f : M.Flat A.range := (R.flat_iff h x A).mp q.flat
  haveI := M.root_finite f
  letI : Fintype (M.Root A.range) := Fintype.ofFinite _
  obtain ⟨r⟩ := R.match_curvature h x A q f
  let p := R.restricted h x f
  have e (v : V) : v ∈ L ↔ A.equivRange v ∈ M.periods f := by
    rw [q.periods,R.endpoint h,← p.periods]
    change x = R.Exp h x (A v) ↔ R.Exp h x (A v) = R.Exp h x 0
    rw [R.Exp_zero,eq_comm]
  refine ⟨p.reindex r q.simple q.nonzero e,R.Exp_zero h x,fun v => ?_⟩
  rw [R.endpoint h]
  rfl

end Reflections
end
end PolarHeat.Riemann
