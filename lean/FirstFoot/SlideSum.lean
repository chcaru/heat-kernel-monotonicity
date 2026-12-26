/-
Sliding a period and reflecting the labels in a sum.
-/
import FirstFoot.MotionMean

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def slide (p : ℤ) (X : ℤ → ℝ) (i : ℤ) := X (i+p)

variable {n : ℕ} {T : ℝ} {X : ℤ → ℝ}

theorem OrderedLift.slide (hr : OrderedLift n T X) (p : ℤ) :
    OrderedLift n T (FirstFoot.slide p X) := by
  refine ⟨fun _ _ h => hr.strict (add_lt_add_left h _),?_⟩
  intro i
  change X (i+n+p) = X (i+p)+2*T
  rw [add_right_comm,hr.shift]

theorem sum_slide (hr : OrderedLift n T X) (p : ℕ) :
    (∑ i ∈ range n, slide p X i) = (∑ i ∈ range n, X i)+2*p*T := by
  induction p with
  | zero => simp [slide]
  | succ p ih =>
    let f := fun i : ℕ => slide p X i
    have he := sum_range_sub f n
    rw [sum_sub_distrib] at he
    have hc (i : ℕ) : f (i+1) = slide (↑(p+1:ℕ)) X i := by
      unfold f slide
      push_cast
      congr 1
      ring
    have hs : f n = f 0+2*T := by
      unfold f slide; rw [Nat.cast_zero,zero_add,add_comm,hr.shift]
    simp_rw [hc] at he
    change (∑ i ∈ range n, f i) = _ at ih
    push_cast at he ⊢
    linarith only [he,ih,hs]

end
end HeatKernel.FirstFoot
