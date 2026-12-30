/-
Transport the full exponential and the Jacobi metric to the matched flat.
-/
import PolarHeat.MatchedAxes
import PolarHeat.PullFlats
import PolarHeat.RadialMetric

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Factor V} {P : κ → Factor W}
open Deck

open JacobiFrame
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
variable {M : LocalFlats X L} {T : Transvection M}
    {J : JacobiFrame Q} (c : ∀ v, v ∈ Λ ↔ A v ∈ L)

def RadialMetric.pull (r : RootMatch Q P A) (D : RadialMetric P T) {B : J.E ≃ₗᵢ[ℝ] D.J.E}
    (h : Aligned J D.J A B) : RadialMetric Q (T.pull c) where
  J := J
  endpoint := D.endpoint ∘ B
  flat x := by rw [Function.comp_apply,← h.axis,D.flat]; rfl
  rays w := by
    obtain ⟨e,v,hv,he⟩ := D.rays (B w)
    refine ⟨e,A.symm v,by simpa using hv,?_⟩
    intro t
    simpa [Transvection.pull] using he t
  openAt x hx U hU := by
    rw [Set.image_comp]
    apply D.openAt (A x) (r.regular hx)
    rw [h.axis]
    exact B.toHomeomorph.isOpenMap.image_mem_nhds hU
  jacobi x ε hε := by
    have hb : Tendsto B (𝓝 0) (𝓝 0) := by simpa using B.continuous.tendsto 0
    filter_upwards [hb.eventually (D.jacobi (A x) ε hε)] with v hv
    rw [h.axis,h.lengths,B.norm_map,← map_add] at hv
    exact hv
  conjugate := by
    rintro a _ ⟨f,hf,rfl⟩
    obtain ⟨e,rfl⟩ := D.conjugate _ f hf
    exact ⟨e,rfl⟩
end
end PolarHeat
