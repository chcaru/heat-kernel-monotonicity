/-
The intrinsic angle metric and its equality case. At every point between
two endpoints, the heat agrees with the corresponding torus ray.
-/
import ClassicalGroups.SegmentEquality
import ClassicalGroups.Torus

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {t : ℝ}

theorem dist_triangle (P V Q : M.El) : M.dist P Q ≤ M.dist P V + M.dist V Q := by
  rcases (M.dist_nn P V).eq_or_lt with h|h
  · have he := (M.dist_zero _ _).mp h.symm
    subst V
    simp [← h]
  rcases (M.dist_nn V Q).eq_or_lt with k|k
  · have he := (M.dist_zero _ _).mp k.symm
    subst V
    simp [← k]
  let w := (M.frame P Q).b
  have hp : price w P.val Q.val / (M.dist P V + M.dist V Q) ≤
      2 * (M.dist P V + M.dist V Q) :=
    column_bound h k (fun i => angle_nonneg _ _ _)
      (fun i => angle_triangle P.val V.val Q.val (w.orthonormal.norm_eq_one i))
      (M.price_le P V w) (M.price_le V Q w)
  have hu := (div_le_iff₀ (add_pos h k)).mp hp
  unfold w at hu
  rw [M.price_dist] at hu
  nlinarith

abbrev metric : MetricSpace M.El where
  dist := M.dist
  dist_self P := (M.dist_zero P P).mpr rfl
  dist_comm := M.dist_symm
  dist_triangle := M.dist_triangle
  eq_of_dist_eq_zero h := (M.dist_zero _ _).mp h

theorem heat_between (ht : 0 < t) (P V Q : M.El) (hq : 0 < M.dist P Q)
    (hs : M.dist P Q = M.dist P V + M.dist V Q) :
    M.heat t P V = M.G.angular t ((M.dist P V / M.dist P Q) • M.angles P Q) := by
  rcases (M.dist_nn P V).eq_or_lt with h|h
  · have he := (M.dist_zero _ _).mp h.symm
    subst V
    simp only [← h,zero_div,zero_smul]
    simpa using M.heat_turn ht P (M.frame P Q)
      (show Principal (0 : Coord M.r) from fun i => by simp [pi_pos.le])
  rcases (M.dist_nn V Q).eq_or_lt with k|k
  · have he := (M.dist_zero _ _).mp k.symm
    subst V
    rw [div_self hq.ne',one_smul]
    rfl
  let w := (M.frame P Q).b
  have hu : price w P.val Q.val = 2 * (M.dist P V + M.dist V Q)^2 := by
    rw [← hs,M.price_dist]
  have hv := column_exact h k (fun i => angle_nonneg _ _ _)
    (fun i => angle_triangle P.val V.val Q.val (w.orthonormal.norm_eq_one i))
    (M.price_le P V w) (M.price_le V Q w) hu
  refine M.heat_basis ht _ _ (b := w) hv.1 ?_
  intro i
  have ha : ∀ a : ℝ, doubled M.G.extra (a • M.angles P Q) i =
      a * doubled M.G.extra (M.angles P Q) i := by
    intro a
    rcases i with (i|i)|i <;> simp [doubled]
  rw [ha,abs_mul,abs_of_pos (div_pos h hq),hs,costs,hv.2]
  exact congrArg (_ * ·) ((M.resolves P Q).cost_eq i)
end Model

end Polar
end
end HeatKernel.ClassicalGroups
