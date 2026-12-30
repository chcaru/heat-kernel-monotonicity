/-
Global symmetric forms and the finite group of central translations on the simply connected source.
-/
import PolarHeat.MarkedClassification
import PolarHeat.IntrinsicCorootIff
import PolarHeat.FlatChambers
import PolarHeat.IntrinsicIrreducible
import PolarHeat.FiniteCenter
import PolarHeat.NonreducedCenter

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

/-- Marked symmetric quotients of a fixed compact source. -/
structure Restricted.Forms : Prop where
  simple : SimplyConnectedSpace X ↔ Λ = corootSpan Q
  nonreduced : Irreducible X → ∀ a ∈ Dynkin.roots Q, (2:ℝ) • a ∈ Dynkin.roots Q →
    coweights Q = corootSpan Q
  moves : ∀ z ∈ coweights Q, ∀ e ∈ transvections R.s, ∀ x, e (d.move z x) = d.move z (e x)
  recovery : ∀ {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)],
    Symmetric T Y → ∀ p : X → Y, LocalCover p → ∃! D : Submodule ℤ V, q.Marked R d D T p
  realizes : ∀ D : Submodule ℤ V,
    (∃ (Y : Type) (_ : MetricSpace Y) (T : Type) (_ : NormedAddCommGroup T)
      (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T) (_ : ChartedSpace T Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)) (p : X → Y),
      Symmetric T Y ∧ q.Marked R d D T p) ↔ Λ ≤ D ∧ D ≤ coweights Q ∧ DiscreteTopology D
  identity : ∀ {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {Z : Type} [MetricSpace Z] [ChartedSpace B Z]
    [RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,B) z)],
    Symmetric T Y → Symmetric B Z → ∀ (p : X → Y) (r : X → Z) (D L : Submodule ℤ V),
    q.Marked R d D T p → q.Marked R d L B r → ((∃! e : Y ≃ᵢ Z, ∀ x, e (p x) = r x) ↔ D = L)
  subgroups : SimplyConnectedSpace X → Finite (Center Q) ∧
    ∃ F : AddSubgroup (Center Q) ≃o Set.Icc (corootSpan Q) (coweights Q),
      (∀ H, ∀ v : coweights Q, v.val ∈ (F H).val ↔
        ((corootSpan Q).comap (coweights Q).subtype).mkQ v ∈ H) ∧
      (∀ D, Λ ≤ D ∧ D ≤ coweights Q ∧ DiscreteTopology D ↔ ∃! H, (F H).val = D)

include s in
set_option maxHeartbeats 530000 in
theorem Restricted.forms : q.Forms R d := by
  obtain ⟨u,hu⟩ := (q.chambers s).regular
  let f := hu.toArrangement
  refine ⟨q.simply_iff s,?_,fun _ hz _ he => d.commutes hz he,?_,fun _ => q.marked_iff s R d,?_,?_⟩
  · exact fun hi _ ha hd => Harmonic.Alcove.nonreduced ⟨f,(q.irreducible_iff s).mp hi⟩ ha hd
  · exact fun u _ c => q.classify_cover s R d u c
  · exact fun u v _ _ _ _ =>
      q.equivalent_forms s R d u v
  intro hs
  haveI := s.compact
  haveI : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  have hc := q.full_of_source s ⟨X,inferInstance,inferInstance,inferInstance,
    inferInstance,id,continuous_id,(Homeomorph.refl X).isOpenMap⟩
  let F := Harmonic.Alcove.subgroups (central f).lower
  refine ⟨finite_center f hc,F,subgroups_mem _,fun D => ?_⟩
  rw [(q.simply_iff s).mp hs]
  constructor
  · rintro ⟨lo,hi,-⟩
    let P : Set.Icc (corootSpan Q) (coweights Q) := ⟨D,lo,hi⟩
    refine ⟨F.symm P,congrArg Subtype.val (F.apply_symm_apply P),fun H h => ?_⟩
    exact F.injective ((Subtype.ext h : F H = P).trans (F.apply_symm_apply P).symm)
  rintro ⟨H,rfl,-⟩
  exact ⟨(F H).property.1,(F H).property.2,discrete_full hc (F H).property.2⟩

end
end PolarHeat.Riemann
