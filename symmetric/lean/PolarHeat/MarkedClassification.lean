/-
Existence, recovery and uniqueness over the marked source for global forms.
-/
import PolarHeat.MarkedForm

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

include s u c in
theorem Restricted.classify_cover : ∃! D : Submodule ℤ V, q.Marked R d D T p := by
  obtain ⟨D,⟨lo,hi,hf,-⟩,hu⟩ := q.quotient_lattice s R d u c
  refine ⟨D,q.marked s R d u c lo hi hf,fun L h => hu L
    ⟨h.lower,h.upper,h.fibers,fun v => ?_,h.length⟩⟩
  simpa only [Function.comp_apply,map_zero] using
    d.recovers h.lower h.upper h.fibers (q.flat_equality s) v

include s in
theorem Restricted.marked_iff :
    (∃ (Y : Type) (_ : MetricSpace Y) (T : Type) (_ : NormedAddCommGroup T)
      (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T) (_ : ChartedSpace T Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)) (p : X → Y),
      Symmetric T Y ∧ q.Marked R d D T p) ↔ Λ ≤ D ∧ D ≤ coweights Q ∧ DiscreteTopology D := by
  constructor
  · rintro ⟨Y,_,T,_,_,_,_,_,p,u,h⟩
    exact ⟨h.lower,h.upper,h.discrete⟩
  rintro ⟨lo,hi,hd⟩
  obtain ⟨Y,m,T,h₀,h₁,h₂,h₃,h₄,p,u,c,hf,-⟩ := q.intermediate s R d lo hi
  exact ⟨Y,m,T,h₀,h₁,h₂,h₃,h₄,p,u,q.marked s R d u c lo hi hf⟩

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {Z : Type} [MetricSpace Z] [ChartedSpace B Z]
    [RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,B) z)]
    (v : Symmetric B Z) {r : X → Z}

include s u v in
theorem Restricted.equivalent_forms {L : Submodule ℤ V}
    (hp : q.Marked R d D T p) (hr : q.Marked R d L B r) :
    (∃! e : Y ≃ᵢ Z, ∀ x, e (p x) = r x) ↔ D = L := by
  haveI := s.compact
  haveI := u.compact
  haveI := v.compact
  obtain ⟨S⟩ := u.reflections
  obtain ⟨U⟩ := v.reflections
  constructor
  · rintro ⟨e,he,-⟩
    ext w
    rw [← d.recovers hp.lower hp.upper hp.fibers (q.flat_equality s),
      ← d.recovers hr.lower hr.upper hr.fibers (q.flat_equality s),← he,← he,e.injective.eq_iff]
  rintro rfl
  exact d.unique_quotient hp.fibers hr.fibers (hp.projection.covering S.joined R.joined)
    (hr.projection.covering U.joined R.joined)

end
end PolarHeat.Riemann
