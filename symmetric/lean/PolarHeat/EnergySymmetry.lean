/-
Symmetry and strict convexity along each restricted-root string.
-/
import PolarHeat.RadialBands
import PolarHeat.SignedCorootsSet

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


def linearCost (R : ι → Factor V) (v : V) := mass R (fun a => |⟪v,a⟫|)

lemma split_energy (R : ι → Factor V) (v : V) :
    energy R v = ‖v‖^2 + linearCost R v / 2 := rfl

lemma cost_nonneg (R : ι → Factor V) (v : V) :
    0 ≤ linearCost R v := sum_nonneg fun i _ => mul_nonneg (R i).nonneg (abs_nonneg _)

lemma energy_le (R : ι → Factor V) (v : V) : ‖v‖^2 ≤ energy R v :=
  le_add_of_nonneg_right (div_nonneg (cost_nonneg ..) two_pos.le)

lemma linear_invariant (h : Weyl R) (i : ι) (v : V) :
    linearCost R (reflect (R i).a v) = linearCost R v := by
  let T := reflect (R i).a
  have e : (fun a => |⟪T v,a⟫|) = (fun a => |⟪v,a⟫|) ∘ T := by
    funext a
    have he : T (T a) = a := Mirror.invol ..
    have hh := T.inner_map_map v (T a)
    rw [he] at hh
    exact congrArg _root_.abs hh
  exact (congrArg (mass R) e).trans (h i _ fun a => by simp)

lemma energy_invariant (h : Weyl R) (i : ι) (v : V) :
    energy R (reflect (R i).a v) = energy R v := by
  rw [split_energy,split_energy,linear_invariant h,LinearIsometryEquiv.norm_map]

lemma linear_convex (R : ι → Factor V) (u v : V) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    linearCost R ((1-t) • u + t • v) ≤ (1-t)*linearCost R u + t*linearCost R v := by
  unfold linearCost mass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  dsimp only
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,mul_left_comm (1-t),
    mul_left_comm t,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (R i).nonneg
  simpa [abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)] using
    abs_add_le ((1-t)*⟪u,(R i).a⟫) (t*⟪v,(R i).a⟫)
end
end PolarHeat.Harmonic
