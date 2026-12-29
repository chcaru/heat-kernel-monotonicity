/-
A single component of the barycentric equation forces the middle amplitude to be smaller.
-/
import PolarHeat.WeightTies
import PolarHeat.ThreeSheets

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


namespace Frame

lemma mean_bound [FiniteDimensional ℝ V] [DiscreteTopology (weights e)]
    (h : Frame r e) (c : CentralTests R (weights e) (coroots e)) (hij : i ≠ j) :
    amp R (triangle e i j - e i) < amp R (triangle e i j) := by
  classical
  have ht := h.weight_triple hij
  have hd : e i - (e i + e j) ∉ coroots e := by
    rw [show e i-(e i+e j) = -e j by abel,Submodule.neg_mem_iff];exact h.no_one j
  have hl := ht.location (h.no_one i) (h.no_two hij) hd
  let q := triangle e i j
  have hp : PointTest (weights e) q (e i) := by
    intro F hF
    have h0 := ht.contact.point ht.center F hF
    have h1 := ht.contact.point ht.left F hF
    rw [sub_zero] at h0
    rw [map_sub,h0,zero_sub,neg_eq_zero] at h1
    exact h1
  have hb := c.mean q _ hl _ hp
  rw [sum_insert (by simp [ht.first.symm,ht.second.symm]),sum_insert (by simp [ht.sep]),
      sum_singleton,sub_zero] at hb
  have hv : ⟪q,e i⟫ = r * (1 - 1/(n:ℝ))/2 := by
    rw [real_inner_comm,h.value,show atIndex r e q i =
      ((1+1/(n:ℝ))/2) * atIndex r e (e i) i + ((1-1/(n:ℝ))/2) * atIndex r e (e j) i by
        simp only [q,triangle,atIndex,inner_add_right,real_inner_smul_right],
      h.gram,h.gram,if_pos rfl,if_neg hij];ring
  rw [inner_sub_left,inner_sub_left,inner_add_left,hv,(h.value (e i) i).trans (congrArg (r * ·) (h.gram i i)),
      (h.value (e i) j).trans (congrArg (r * ·) (h.gram j i)),if_pos rfl,if_neg (Ne.symm hij)] at hb
  obtain ⟨-,hu⟩ := h.reciprocals
  have hu' : 0 < r*(1-3*(1/(n:ℝ)))/2 * amp R (q-(e i+e j)) :=
    mul_pos (div_pos (mul_pos h.pos (by linarith)) two_pos) (exp_pos _)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ r*(1-1/(n:ℝ))/2 by
    exact div_nonneg (mul_nonneg h.pos.le (by linarith)) two_pos.le)
  change _ * amp R (q-e i) < _ * amp R q
  linarith only [hb,hu']

end Frame
end
end PolarHeat.TypeA
