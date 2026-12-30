/-
The isometric covering realizes the same roots and exactly the prescribed quotient data.
-/
import PolarHeat.CoverSmoothness
import PolarHeat.CentralDegree
import PolarHeat.IntermediateQuotient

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

variable (R : Reflections E X) (d : CentralAction Q Λ (q.expo ∘ q.J.axis) R.s)
    {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    (u : Symmetric T Y) {p : X → Y} (c : LocalCover p)

/-- Geometry of a marked form. The source and target can have different model spaces.
The equality of projected exponentials keeps track of the original flat. -/
structure Restricted.Marked (D : Submodule ℤ V) (T : Type)
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)] (p : X → Y) : Prop where
  lower : Λ ≤ D
  upper : D ≤ coweights Q
  discrete : DiscreteTopology D
  projection : LocalCover p
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ p
  fibers : d.Fibers D p
  size : ∀ x, ∃ e : (D ⧸ Λ.comap D.subtype) ≃ {y // p y = p x},
    ∀ v : D, (e ((Λ.comap D.subtype).mkQ v)).val = d.move v x
  length : ∀ x y, IsLeast ((fun z => dist x (d.move z y)) '' (D : Set V)) (dist (p x) (p y))
  flat : ∃ r : Restricted T Y Q D, r.J = q.J ∧ r.expo ∘ r.J.axis = p ∘ q.expo ∘ q.J.axis

include s u c in
set_option maxHeartbeats 520000 in
theorem Restricted.marked (lo : Λ ≤ D) (hi : D ≤ coweights Q) (hf : d.Fibers D p) :
    q.Marked R d D T p := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  haveI := u.compact
  haveI := u.manifold
  haveI := u.distance
  haveI := u.tensor
  have hp : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ p := fun x => (c.local_data E T x).1
  have he (v) : p (q.expo (q.J.axis v)) = p (q.expo 0) ↔ v ∈ D := by
    simpa only [Function.comp_apply,map_zero] using
      d.recovers lo hi hf (q.flat_equality s) v
  obtain ⟨r,hj,ha⟩ := q.project s u c (hp.comp q.smooth) (c.local_data E T (q.expo 0)).2 he
  obtain ⟨g,-,-,-⟩ := r.presentation u
  obtain ⟨S⟩ := u.reflections
  exact ⟨lo,hi,g.discrete,c,hp,hf,d.degree hi hf,d.minimum hf (c.covering S.joined R.joined),
    r,hj,ha⟩

end
end PolarHeat.Riemann
