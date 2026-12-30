/-
A spanning, nonempty, connected restricted root system gives a nontrivial compact nonsplit universal Riemannian cover.
-/
import PolarHeat.UniversalCoroot
import PolarHeat.TangentSplit
import PolarHeat.ConnectedSummand
import PolarHeat.MatchedConnected
import PolarHeat.IntrinsicProduct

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


open Deck



include q s in
omit [FiniteDimensional ℝ V] in
theorem Restricted.nonsplit (hc : RootConnected Q) : ¬ Splits X := by
  intro hs
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨e,he⟩ := q.initial
  let x := q.expo 0
  let M := R.pair h x
  let F := (e.toLinearIsometry.comp q.J.axis).range
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  have hf : M.Flat F := R.intrinsic_flat h q e he
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  obtain ⟨r⟩ := R.roots_agree h q e he
  obtain ⟨D,hd,hn,ht⟩ := Rectangle.tangent_split (q := R.orbit h x) hs
  exact (hd.trivial hf (r.connected hc)).elim hn ht

include q s in
theorem Restricted.irreducible (hc : RootConnected Q) : Irreducible X := by
  obtain ⟨Y,_,_,_,p,sy,c,sc,⟨r⟩⟩ := q.universal s hc.full
  haveI := sy.compact
  haveI := sy.distance
  exact ⟨Y,inferInstance,sy.compact,sc,r.nontrivial_of_root sy hc.some,
    p,c.metric,segments E,r.nonsplit sy hc⟩

theorem Realizes.irreducible (r : Realizes X Q Λ) (hc : RootConnected Q) :
    Irreducible X := by
  obtain ⟨B,_,_,_,_,_,h,⟨p⟩⟩ := r
  exact p.irreducible h hc

end
end PolarHeat.Riemann
