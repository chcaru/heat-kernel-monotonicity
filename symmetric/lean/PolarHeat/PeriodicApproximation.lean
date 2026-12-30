/-
Uniform trigonometric approximation on the full flat with arbitrary period lattice.
-/
import PolarHeat.IntegralMonomials

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open UnitAddTorus Module
variable [FiniteDimensional ℝ V] {d : ℕ} (b : Basis (Fin d) ℝ V)
    {F G : V → ℂ}

lemma pullback_span {f : C(UnitAddTorus (Fin d), ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range mFourier)) :
    (fun x => f (wrap b x)) ∈ Exponentials (periods b) := by
  induction hf using Submodule.span_induction with
  | mem _ h => obtain ⟨m,rfl⟩ := h; exact monomial b m
  | zero => exact (Exponentials (periods b)).zero_mem
  | add _ _ _ _ a c => exact (Exponentials (periods b)).add_mem a c
  | smul s _ _ i => exact (Exponentials (periods b)).smul_mem s i

theorem fourier_approx [DiscreteTopology L] [IsZLattice ℝ L] (h : Continuous F)
    (hp : ∀ x, ∀ z ∈ L, F (x-z) = F x) (ht : 0 < t) :
    ∃ G ∈ Exponentials L, ∀ x, ‖F x - G x‖ < t := by
  obtain ⟨n,b,rfl⟩ := basis_of_periods L
  obtain ⟨f,hf⟩ := coordinates b h hp
  have he : f ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]
    trivial
  obtain ⟨g,hg,hg'⟩ := Metric.mem_closure_iff.mp he t ht
  refine ⟨_,pullback_span b hg,fun x => ?_⟩
  rw [← hf x,← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (wrap b x)).trans_lt hg'

end
end PolarHeat.Harmonic
