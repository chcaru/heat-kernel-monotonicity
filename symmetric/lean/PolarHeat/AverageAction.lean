/-
The averaged triangular operator is invariant on arbitrary tests, including odd tests.
-/
import PolarHeat.AverageStrings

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

theorem symmetrize (p : CentralForm R L) (hu : integerOn L u) (g : V → ℝ) :
    average R u (fun x => symAction R x g) = average R u (fun x => action R x g) := by
  simp only [symAction,action,mass,remainder,average_add]
  congr 1
  rw [average_sum,average_sum]
  apply sum_congr rfl
  intro i _
  simp only [mul_assoc,average_scale,average_reverse p hu i]

theorem action_invariant (p : CentralForm R L) (w : Weyl R) (hu : integerOn L u)
    (k : group R) (g : V → ℝ) :
    average R u (fun x => action R x (g ∘ k.val)) = average R u (fun x => action R x g) := by
  rw [← symmetrize p hu,← symmetrize p hu]
  simp_rw [symAction_comp w k]
  exact average_comp k u (fun v => symAction R v g)

lemma action_average (R : ι → Factor V) [Fintype (group R)] (u : V) (g : V → ℝ) :
    action R u (fun x => average R x g) =
      sizeInv R * ∑ k : group R, action R u (g ∘ k.val) := by
  simp only [action,average_apply,remainder,row,Function.comp_apply]
  rw [sum_add_distrib,← mul_sum,mul_add,mul_left_comm (energy R u),sum_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,mul_left_comm,← mul_sum,sum_comm]

end
end PolarHeat.Harmonic
