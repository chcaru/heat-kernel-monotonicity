/-
Index every contribution by a Weyl element, root and position inside its string.
-/
import PolarHeat.AverageAction
import PolarHeat.StringEnergy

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

theorem average_action (p : CentralForm R L) (w : Weyl R) (hu : integerOn L u)
    (g : V → ℝ) :
    average R u (fun x => action R x g) =
      average R u (fun x => action R x (fun y => average R y g)) := by
  simp_rw [action_average R _ g]
  rw [average_scale,average_sum]
  simp_rw [action_invariant p w hu]
  exact (average_const (R := R) u (average R u (fun x => action R x g))).symm

/-- An internal frequency in one of the reflected strings of an orbit. -/
abbrev Interior (R : ι → Factor V) (u : V) :=
  Σ k : group R, Σ i : ι, Fin (steps (R i).a (k.val u))

def node (R : ι → Factor V) (u : V) (j : Interior R u) :=
  step (R j.2.1).a (j.1.val u) j.2.2

def coeff (R : ι → Factor V) [Fintype (group R)] (u : V) (j : Interior R u) :=
  sizeInv R * ((R j.2.1).m * |⟪j.1.val u,(R j.2.1).a⟫|)

omit [Fintype ι] in
lemma coeff_nonneg (j : Interior R u) : 0 ≤ coeff R u j :=
  mul_nonneg sizeInv_pos.le (mul_nonneg (R _).nonneg (abs_nonneg _))

omit [Fintype ι] [Fintype (group R)] in
lemma node_integral (p : CentralForm R L) (hu : integerOn L u) (j : Interior R u) :
    integerOn L (node R u j) :=
  step_integral p (group.integral j.1 p hu) _ _

omit [Fintype (group R)] in
lemma node_energy (p : CentralForm R L) (w : Weyl R) (j : Interior R u) :
    energy R (node R u j) < energy R u :=
  (string_strict p w j.2.1 j.2.2.isLt).2.trans_eq (group.preserves j.1 w u)

omit [Fintype (group R)] in
lemma Below.node (h : Below R q u v) (p : CentralForm R L) (f : Oriented R q)
    (hu : integerOn L u) (j : Interior R u) : Below R q (Harmonic.node R u j) v :=
  (h.moved (show j.1.val u ∈ orbit R u from ⟨j.1,rfl⟩)).step_bound p f
    (group.integral j.1 p hu) j.2.1 j.2.2.isLt

end
end PolarHeat.Harmonic
