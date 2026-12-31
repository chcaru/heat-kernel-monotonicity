/-
The classical action commutes with every isometry, so it preserves data invariant under the connected pole stabilizer.
-/
import PolarHeat.IntrinsicExtra
import PolarHeat.SmoothedTrajectories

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Harmonic
variable {m : ℕ}

variable {σ : X → X ≃ᵢ X} {f : X → ℝ} {t : ℝ}

omit [BorelSpace X] in
lemma Symmetric.action_comp (a : X ≃ᵢ X) (hf : Continuous f) (ht : 0 ≤ t) :
    action μ K (f ∘ a) t = action μ K f t ∘ a := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  exact (k.solves _ (hf.comp a.continuous)).unique ((k.solves f hf).map E a.symm)
    (fun x => by simp [action]) ht

omit [BorelSpace X] in
theorem Symmetric.invariant_data {x : X} (hf : Continuous f) (hi : PoleInvariant σ x f)
    (ht : 0 ≤ t) : PoleInvariant σ x (action μ K f t) := by
  intro u hu y
  have h : connectedIsotropy σ x ⊆ {u | ∃ e ∈ transvections σ, e x = x ∧ u = e} :=
    connectedComponentIn_subset _ _
  obtain ⟨a,_,_,rfl⟩ := h hu
  have e : f ∘ a = f := funext (hi a hu)
  have hh := s.action_comp k a hf ht
  rw [e] at hh
  exact (congrFun hh y).symm

end
end PolarHeat.Riemann
