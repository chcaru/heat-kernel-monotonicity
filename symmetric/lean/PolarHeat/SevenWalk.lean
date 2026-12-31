/-
The orbit is obtained by the ordinary orthogonal reflections, with both signs and constant norm.
-/
import PolarHeat.SevenNodes

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

variable (g : Diagram 1 a)
include g

lemma label_move (l : Row 7) (i : Fin 7) :
    label a (move l i) = reflection 1 (a i) (label a l) := by
  rw [label,← g.reflect,label,reflection,reflection,real_inner_smul_right,
    smul_sub,smul_smul,mul_div_assoc]

lemma node_step (hx : x ∈ nodes a) (i) : reflection 1 (a i) x ∈ nodes a := by
  obtain ⟨l,h,rfl⟩ := node_iff.mp hx
  exact node_iff.mpr ⟨_,h.step i,label_move g l i⟩

lemma node_induction {P : V → Prop} (start : P (base a))
    (step : ∀ x ∈ nodes a, P x → ∀ i, P (reflection 1 (a i) x)) (hx : x ∈ nodes a) : P x := by
  obtain ⟨l,h,rfl⟩ := node_iff.mp hx
  clear hx
  induction h with
  | start => rwa [← base_eq]
  | @step l h i ih =>
    rw [label_move g]
    exact step _ (node_iff.mpr ⟨l,h,rfl⟩) ih i

lemma node_neg (hx : x ∈ nodes a) : -x ∈ nodes a := by
  refine node_induction g (P := fun y => -y ∈ nodes a) ?_ ?_ hx
  · have h : -(E7.M E7.first) ∈ E7.waves := by decide +kernel
    exact ⟨_,h,by rw [base_eq,label,combine_neg,smul_neg];rfl⟩
  intro y _ hy i
  simpa only [reflection,inner_neg_right,neg_div,neg_smul,neg_sub_neg,neg_sub] using node_step g hy i

lemma node_size (hx : x ∈ nodes a) : ‖x‖^2 = 3/2 := by
  refine node_induction g (P := fun y => ‖y‖^2 = 3/2) ?_ ?_ hx
  · rw [base,← real_inner_self_eq_norm_sq,g.gram_dual checked7 orbits7]
    rw [show E7.M E7.first E7.first = 3 by decide,show E7.δ = 2 by decide]
    norm_num
  intro y _ hy i
  rw [← real_inner_self_eq_norm_sq,reflection_inner one_pos (g.self i),
    real_inner_self_eq_norm_sq,hy]

end
end PolarHeat.Seven
