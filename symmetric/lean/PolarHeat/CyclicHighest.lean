/-
The highest root is an allowed nonzero frequency at every quotient and attains the two-layer bound.
-/
import PolarHeat.CyclicAlternatives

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

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

namespace Weights
variable (h : Weights r m e R)
include h

lemma signed (x : V) : energy R (-x) = energy R x := by
  apply mul_left_cancel₀ h.pos.ne'
  rw [h.formula,h.formula]
  have hz (i j) : projection e (-x) i - projection e (-x) j =
      -(projection e x i - projection e x j) := by simp [projection];ring
  simp only [quadratic,linear,hz,neg_sq,abs_neg]

lemma root_info (hi : L ≤ weights e) (hne : i ≠ j) :
    integerOn L (root r e i j) ∧ root r e i j ≠ 0 ∧ energy R (root r e i j) = highest n r m := by
  refine ⟨fun _ hz => h.p_int (hi hz) i j,?_,?_⟩
  · intro hz
    have hh := h.root_value i j i
    rw [hz,inner_zero_left,if_pos rfl,if_neg hne.symm] at hh
    norm_num at hh
  have ha : Above e {i} (-rescale r (e j)) := by
    intro k hk l _
    obtain rfl := mem_singleton.mp hk
    rw [projection,projection,inner_neg_right,inner_neg_right,real_inner_comm _ (e l),
      real_inner_comm _ (e k)]
    change -atIndex r e (e l) j ≤ -atIndex r e (e k) j
    rw [h.gram,h.gram,if_neg hne.symm]
    split <;> linarith
  have he : root r e i j = omega r e {i} + -rescale r (e j) := by
    simp [omega,vertex,root,rescale,sub_eq_add_neg]
  have hf : omega r e {i} = rescale r (e i) := by simp [omega,vertex]
  apply mul_left_cancel₀ h.pos.ne'
  rw [he,h.split ha,h.compare,hf,h.signed,h.on_spike,h.on_spike,inner_neg_right,mul_neg,
    h.ends,if_neg hne]
  ring

end Weights
end
end PolarHeat.TypeA
