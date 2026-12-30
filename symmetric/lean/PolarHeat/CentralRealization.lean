/-
Construct the quotient as a symmetric manifold with the prescribed marked periods.
-/
import PolarHeat.DescentData
import PolarHeat.ProjectedRoots
import PolarHeat.IntrinsicQuotientLattice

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

variable {D : Submodule ℤ V}

open Harmonic.Alcove
variable {τ : Type} [Finite τ] {w : τ → V}

include s in
set_option maxHeartbeats 800000 in
theorem Restricted.realize_quotient (R : Reflections E X)
    (d : CentralAction Q Λ (q.expo ∘ q.J.axis) R.s) (hi : D ≤ coweights Q)
    (tr : Transversal D Λ w) :
    ∃ (Y : Type) (_ : MetricSpace Y) (T : Type) (_ : NormedAddCommGroup T)
      (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T) (_ : ChartedSpace T Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)) (p : X → Y),
      Symmetric T Y ∧ LocalCover p ∧ d.Fibers D p ∧
      ∃ r : Restricted T Y Q D, r.J = q.J ∧ r.expo ∘ r.J.axis = p ∘ q.expo ∘ q.J.axis := by
  haveI := s.compact
  haveI := s.connected
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨e,he⟩ := q.initial
  let x := q.expo 0
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) := (inferInstance : FiniteDimensional ℝ E)
  obtain ⟨Y,m,p,c,hf,hd⟩ := d.quotient_cover hi tr
  obtain ⟨g⟩ := R.descent h x d hi tr c hf hd
  letI := g.atlas
  letI := g.manifold
  letI := g.speeds.tensor
  have hu := g.symmetric
  have hp : ContMDiff 𝓘(ℝ,q.J.E) 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) ∞ (p ∘ q.expo) := by
    have hh : q.expo = (R.orbit h x).exp ∘ e := funext (R.agree h q e he)
    rw [hh]
    exact g.exp_smooth.comp e.contDiff.contMDiff
  have hr (v) : p (q.expo (q.J.axis v)) = p (q.expo 0) ↔ v ∈ D := by
    simpa only [Function.comp_apply,map_zero] using
      d.recovers tr.sub hi hf (q.flat_equality s) v
  exact ⟨Y,m,TangentSpace 𝓘(ℝ,E) x,inferInstance,inferInstance,inferInstance,g.atlas,
    g.speeds.tensor,p,hu,c,hf,q.project s hu c hp rfl hr⟩

end
end PolarHeat.Riemann
