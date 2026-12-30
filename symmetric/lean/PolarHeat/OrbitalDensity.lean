/-
The polynomial family is uniformly dense among continuous periodic Weyl-invariant functions.
-/
import PolarHeat.TriangularSpan
import PolarHeat.WeylProjection

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

namespace Family

variable (P : Family R L q)

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] {F : V → ℂ}

theorem projected_mem (p : CentralForm R L) (f : Oriented R q) (h : F ∈ Exponentials L) :
    project R F ∈ P.span := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨v,hv,rfl⟩ := h
    rw [project_exp]
    exact P.average_mem p f hv
  | zero => rw [map_zero];exact P.span.zero_mem
  | add _ _ _ _ a b => rw [map_add];exact P.span.add_mem a b
  | smul c _ _ a => rw [map_smul];exact P.span.smul_mem c a

theorem uniform (p : CentralForm R L) (f : Oriented R q)
    (hc : Continuous F) (hp : ∀ x, ∀ z ∈ L, F (x-z) = F x)
    (hi : ∀ k : group R, ∀ x, F (k.val x) = F x) (ht : 0 < t) :
    ∃ G ∈ P.span, ∀ x, ‖F x - G x‖ ≤ t := by
  obtain ⟨G,hg,he⟩ := fourier_approx hc hp ht
  refine ⟨_,P.projected_mem p f hg,fun x => ?_⟩
  have hh := project_bound (R := R) (F := F-G) (t := t) (fun x => (he x).le) x
  rwa [map_sub,project_fixed hi,Pi.sub_apply] at hh

end Family

end
end PolarHeat.Harmonic
