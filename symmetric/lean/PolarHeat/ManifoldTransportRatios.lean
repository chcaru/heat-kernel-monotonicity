/-
Recover both terms of the transport identity on the restricted manifold chart, with their full constants.
-/
import PolarHeat.TripleEuclideanLaplacians
import PolarHeat.RestrictedPresentation
import PolarHeat.SignedWeights

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

open ClassicalType Triple Jacobian InnerProductSpace Real
open scoped Laplacian

include q s

theorem Restricted.transport_ratios {r : ℝ} {f : Fin 3 → V}
    (hf : Chart r f) (hr : Rows Q (rescale r ∘ f) 2 0 1) :
    ∃ n, Harmonic.Natural Q n ∧ ∀ x, Inside r f x →
      let v := entry r f x
      let D := algebraic Q
      let G := geometric Q n
      amp Q x = D x / G x ∧
      radialOp Q (amp Q) x / amp Q x = Δ D x / D x - Δ G x / G x ∧
      Δ D x / D x = -longs (fun y => (1/y)^2) (v 0) (v 1) (v 2) / 2 / r ∧
      Δ G x / G x =
        (-17*π^2 - longs (fun y => (π*cot (π*y))^2) (v 0) (v 1) (v 2) / 2) / r ∧
      radialOp Q (amp Q) x / amp Q x =
        (14*π^2 - longs (fun y => Triple.g y + y*gp y) (v 0) (v 1) (v 2) / 2)/r := by
  obtain ⟨d,_,_,hc,_⟩ := q.presentation s
  obtain ⟨n,hn⟩ := d.dimensions
  have a : ClassicalType.Family (n := 2) r 2 0 1 f Q :=
    ⟨hf,⟨by decide,fun _ => .inl (by norm_num),fun _ _ _ => rfl⟩,by norm_num,
      le_rfl,one_pos,hr⟩
  have b := a.model hc.central
  refine ⟨n,hn,fun x h => ?_⟩
  obtain ⟨u,_,_,e⟩ := division hn (b.generic q.simple h)
  exact ⟨u,e,Jacobian.triple b q.simple hn h⟩
end
end PolarHeat.Riemann
