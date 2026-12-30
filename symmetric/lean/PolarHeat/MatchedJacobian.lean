/-
Transport of Haar averages and weighted polar integrals through a signed root match.
-/
import PolarHeat.MatchedInvariantFunctions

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
open Harmonic Riemann Stratum
namespace JacobiFrame.RootMatch
variable (r : RootMatch Q P A)

variable (c : ∀ v, v ∈ Λ ↔ A v ∈ L)

open MeasureTheory
variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
    {ν : Measure V} {B : Set V} {n : ι → ℕ}

lemma changes (A : V ≃ₗᵢ[ℝ] W) (ν : Measure V) (f : W → ℝ) :
    (∫ y, f y ∂ν.map A) = ∫ v, f (A v) ∂ν := by
  have hp : MeasurePreserving A ν (ν.map A) := ⟨A.continuous.measurable,rfl⟩
  exact (hp.integral_comp A.toHomeomorph.toMeasurableEquiv.measurableEmbedding f).symm

include c in
theorem map_average (h : Average Λ ν B) : Average L (ν.map A) (A '' B) := by
  have hc := h.compact.image A.continuous
  refine ⟨hc,?_,?_⟩
  · apply (ae_map_iff (p := fun x => x ∈ A '' B) A.continuous.aemeasurable hc.measurableSet).mpr
    exact h.carries.mono fun v hv => Set.mem_image_of_mem _ hv
  intro f hf hp a
  have ht : Periodic Λ (f ∘ A) := by
    intro x z hz
    simp only [Function.comp_apply,map_sub,hp _ _ ((c z).mp hz)]
  rw [changes,changes]
  simpa only [Function.comp_apply,map_add,A.apply_symm_apply] using
    h.shift _ (hf.comp A.continuous) ht (A.symm a)

omit [Fintype ι] [Fintype κ] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W] in
lemma dimensions (hn : Natural Q n) (r : RootMatch Q P A) : Natural P (n ∘ r.index.symm) := by
  intro j
  obtain ⟨i,rfl⟩ := r.index.surjective j
  rw [Function.comp_apply,r.index.symm_apply_apply,hn,r.mult]

include r in
lemma map_jacobian (n : ι → ℕ) (f : W → ℝ) :
    (∫ y, jac P (n ∘ r.index.symm) y * f y ∂ν.map A) =
      ∫ v, jac Q n v * f (A v) ∂ν := by
  rw [changes]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => congrArg (· * f (A v)) (Eq.symm ?_)
  apply Fintype.prod_equiv r.index
  intro i
  simp only [Function.comp_apply,r.index.symm_apply_apply]
  rcases r.phase v i with h|h <;> simp [h]
end JacobiFrame.RootMatch
end
end PolarHeat
