/-
Transfer the nonsplitting criterion for an intrinsic compact universal cover to every restricted presentation.
-/
import PolarHeat.NonsplitConnected
import PolarHeat.SameUniversal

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
theorem Restricted.coroot_connected [Nontrivial X] (hc : curved Q = ⊤)
    (hp : Λ = corootSpan Q) (hn : ¬ Splits X) : RootConnected Q := by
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
  let c := R.periods_agree h q e he
  have ht : M.periods hf = corootSpan (M.roots hf) :=
    le_antisymm (r.coroot c hp.le) (R.central h x hf).lower
  exact r.symm.connected ((R.orbit h x).connected_of_nonsplit hf (r.curved_map hc) ht hn)

variable {Y : Type} [MetricSpace Y] {p : Y → X}
    [CompactSpace Y] [SimplyConnectedSpace Y] [Nontrivial Y] (c : LocalCover p)
include q s c

theorem Restricted.cover_connected (hy : PolarHeat.Joined Y) (hn : ¬ Splits Y) :
    RootConnected Q := by
  obtain ⟨Z,_,_,_,sz,_,hz,⟨r⟩⟩ := q.same_universal s c hy hn
  exact r.coroot_connected sz (q.full_of_source s (c.source E)) rfl hz

end
end PolarHeat.Riemann
