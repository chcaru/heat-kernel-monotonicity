/-
An exponential product chart on the compact intermediate cover with a marked identification of the original flat.
-/
import PolarHeat.MatchedProductPeriods
import PolarHeat.MarkedOrbit
import PolarHeat.NoFlatDirections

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

include q s

set_option maxHeartbeats 800000 in
theorem Restricted.matching_factors {Γ : Submodule ℤ V} (heq : Λ = compactPeriods Q Γ) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (P : J → Factor W) (L : Submodule ℤ W) (a : V ≃ₗᵢ[ℝ] W) (u : Restricted E X P L),
      Nonempty (JacobiFrame.RootMatch Q P a) ∧ (∀ x, x ∈ Λ ↔ a x ∈ L) ∧
      (∀ x, q.expo (q.J.axis x) = u.expo (u.J.axis (a x))) ∧
      Uncoupled P L ∧ Nonempty (MarkedProduct X P L (u.expo ∘ u.J.axis)) := by
  subst Λ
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
  let u := R.restricted h x hf
  obtain ⟨_,_,_,hc,_⟩ := u.presentation s
  have hu := r.uncoupled c hc.central
  exact ⟨F,inferInstance,inferInstance,inferInstance,M.Root F,inferInstance,M.roots hf,
    M.periods hf,(e.toLinearIsometry.comp q.J.axis).equivRange,u,⟨r⟩,c,
    fun v => R.agree h q e he (q.J.axis v),hu,
    M.marked_product hf (hu.decomposition hc.central) (R.orbit h x)⟩
end
end PolarHeat.Riemann
