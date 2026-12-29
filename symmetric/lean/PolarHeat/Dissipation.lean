/-
The mixed-sign condition is needed only at regular points.
For a peak tangent to the incident walls the contracted inequality
passes to the face, with no singular Hessian contribution.
-/
import PolarHeat.PositivePart

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

def grad (u : Field V) (z : ℝ × V) : StrongDual ℝ V :=
  (fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ ℝ V)

omit [FiniteDimensional ℝ V] in
lemma grad_apply (u : Field V) (z : ℝ × V) (p : V) :
    grad u z p = D (spatial p) u z := rfl

def matrix (R : ι → Factor V) (x p : V) : V :=
  ∑ i, ((R i).weight x * ⟪(R i).a,p⟫) • (R i).a

def Compatible (P : Set V) (R : ι → Factor V) (x : V) : Prop :=
  ∀ p ∈ P, ∃ C : ℝ, C • p - matrix R x p ∈ P

omit [FiniteDimensional ℝ V] in
lemma matrix_pos (R : ι → Factor V) (x p : V) : 0 ≤ ⟪p,matrix R x p⟫ := by
  rw [matrix, inner_sum]
  refine sum_nonneg fun i _ => ?_
  rw [real_inner_smul_right, real_inner_comm (R i).a p, mul_assoc, ← sq]
  exact mul_nonneg ((R i).weight_nonneg x) (sq_nonneg _)

omit [FiniteDimensional ℝ V] in
lemma grad_matrix (R : ι → Factor V) (u : Field V) (z : ℝ × V) (p : V) :
    grad u z (matrix R z.2 p) = interaction R u z p := by
  simp only [matrix, map_sum, map_smul, smul_eq_mul, grad_apply, interaction]

lemma Flow.dissipative (h : Flow F R u) {P : Set V} (hp : Peak P (grad u z) p)
    (hP : Cone P) (ht : Tangent F z.2 p) (hf : F.Finite) (hc : InteriorPoint F c)
    (hx : z.2 ∈ region F) (hm : ∀ y, InteriorPoint F y → Compatible P R y) :
    0 ≤ interaction R u z p := by
  let y := fun t : ℝ => z.2 + t • (c-z.2)
  have hl : Tendsto (fun t : ℝ => grad u z (matrix R (y t) p))
      (𝓝[>] 0) (𝓝 (interaction R u z p)) := by
    simp only [matrix, map_sum, map_smul, smul_eq_mul, grad_apply, interaction]
    exact tendsto_finsetSum _ fun i _ =>
      ((h.regular i).hessian hf hx hc ht).mul_const _
  apply ge_of_tendsto hl
  filter_upwards [approach hf hx hc] with t hy
  exact hp.dissipate hP (matrix_pos R _ p) (hm _ hy p hp.inside.1)
end
end PolarHeat.PDE
