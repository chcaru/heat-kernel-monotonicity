/-
Classify the fibers and distances of every symmetric quotient of the given manifold.
-/
import PolarHeat.IntrinsicCentralAction
import PolarHeat.CentralQuotientUniqueness
import PolarHeat.UniformCover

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

include s in
theorem Restricted.flat_equality (v w : V) :
    q.expo (q.J.axis v) = q.expo (q.J.axis w) ↔ v-w ∈ Λ := by
  haveI := s.compact
  obtain ⟨g,_,ha,_⟩ := q.presentation s
  haveI := g.discrete
  have ht := g.M.distance (g.complete w) (v-w)
  rw [add_sub_cancel,ha,Function.comp_apply,Function.comp_apply] at ht
  rw [eq_comm,← dist_eq_zero,ht,norm_eq_zero,eq_comm,← map_zero (proj Λ),proj_eq,sub_zero]

include s in
theorem Restricted.quotient_lattice (R : Reflections E X)
    (d : CentralAction Q Λ (q.expo ∘ q.J.axis) R.s)
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {Y : Type} [MetricSpace Y] [ChartedSpace B Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,B) y)]
    (u : Symmetric B Y) {p : X → Y} (c : LocalCover p) :
    ∃! L : Submodule ℤ V, Λ ≤ L ∧ L ≤ coweights Q ∧ d.Fibers L p ∧
      (∀ v, p (q.expo (q.J.axis v)) = p (q.expo 0) ↔ v ∈ L) ∧
      ∀ x y, IsLeast ((fun z => dist x (d.move z y)) '' (L : Set V)) (dist (p x) (p y)) := by
  haveI := s.compact
  haveI := u.compact
  obtain ⟨S⟩ := u.reflections
  have cp := c.covering S.joined R.joined
  have h := R.preserves cp S.metric
  have hf := d.all_fibers R.transitive h cp
  refine ⟨d.kernel p,⟨d.lower p,d.upper p,hf,?_,d.minimum hf cp⟩,?_⟩
  · intro v
    simpa only [Function.comp_apply,map_zero] using
      d.recovers (d.lower p) (d.upper p) hf (q.flat_equality s) v
  exact fun _ he => d.periods_unique he.1 he.2.1 he.2.2.1 (q.flat_equality s) h R.transitive

end
end PolarHeat.Riemann
