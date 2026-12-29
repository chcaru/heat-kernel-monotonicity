/-
Intertwine the integer transitions with actual orthogonal reflections of the metric space.
-/
import PolarHeat.CartanBasis

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}


lemma move_combine (a : Fin n → V) (l : Row n) (i : Fin n) :
    combine a (move l i) = combine a l - (dynkin l i:ℝ) • a i := by
  simp only [combine,move_as,Int.cast_sub,Int.cast_ite,Int.cast_zero,sub_smul,
    sum_sub_distrib,ite_smul,zero_smul,sum_ite_eq',mem_univ,if_true]

def reflection (r : ℝ) (a x : V) := x - (⟪a,x⟫/r) • a

lemma reflection_self (hr : 0 < r) (hx : ‖x‖^2 = 2*r) (y : V) :
    reflection r x (reflection r x y) = y := by
  have he : ⟪x,reflection r x y⟫ = -⟪x,y⟫ := by
    rw [reflection,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx]
    field_simp
    ring
  rw [reflection,he,neg_div,neg_smul,reflection]
  abel

lemma reflection_inner (hr : 0 < r) (hx : ‖x‖^2 = 2*r) (y z : V) :
    ⟪reflection r x y,reflection r x z⟫ = ⟪y,z⟫ := by
  simp only [reflection,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm x y,hx]
  field_simp
  ring

lemma reflection_linear (r : ℝ) (x y z : V) (c : ℝ) :
    reflection r x (y-c • z) = reflection r x y - c • reflection r x z := by
  simp only [reflection,inner_sub_right,real_inner_smul_right,smul_sub,smul_smul]
  rw [sub_div,mul_div_assoc,sub_smul]
  abel

lemma Diagram.reflect (h : Diagram r a) (l : Row n) (i : Fin n) :
    reflection r (a i) (combine a l) = combine a (move l i) := by
  rw [reflection,h.evaluation,mul_div_cancel_left₀ _ h.pos.ne',move_combine]

lemma Reach.trans {v : Row n} (h : Reach l u) (hg : Reach u v) : Reach l v := by
  induction hg with
  | start => exact h
  | step _ i ih => exact ih.step i

lemma Reach.symm (h : Reach l u) : Reach u l := by
  induction h with
  | start => exact .start
  | @step y _ i ih =>
    have he : Reach (move y i) y := by simpa only [move_twice] using (start (t := move y i)).step i
    exact he.trans ih
end
end PolarHeat.Exceptional
