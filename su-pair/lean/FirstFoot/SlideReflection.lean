/-
Exact total of the signed intervals at any tilt.
-/
import FirstFoot.SlideSum

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n : ℕ} {T : ℝ} {X : ℤ → ℝ}

theorem sum_back (hr : OrderedLift n T X) :
    (∑ i ∈ range n, X (0-i)) = (∑ i ∈ range n,X i)-2*((n:ℝ)-1)*T := by
  let f := fun i : ℕ => X (0-i)
  have he := sum_range_sub f n
  have hc (i : ℕ) (hi : i ∈ range n) :
      f (i+1) = X (↑(n-1-i:ℕ))-2*T := by
    rw [mem_range] at hi
    unfold f
    rw [← hr.shift_sub]
    congr 1; omega
  have hs : f n = f 0-2*T := by
    unfold f; rw [Nat.cast_zero,sub_zero,hr.shift_sub]
  rw [sum_sub_distrib,sum_congr rfl hc,sum_sub_distrib,sum_range_reflect
    (fun i => X i),sum_const,card_range,nsmul_eq_mul,hs] at he
  change (∑ i ∈ range n, f i) = _
  linarith only [he]

theorem slide_intervals (hr : OrderedLift n T X) (p : ℕ) (x : ℝ) :
    let Y := slide p X
    (∑ i ∈ range n, (x-Y (0-i)-(Y i-x))) =
      2*n*x-2*(∑ i ∈ range n,X i)-4*p*T+2*((n:ℝ)-1)*T := by
  dsimp only
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_back (hr.slide p),sum_slide hr p]
  ring

end
end HeatKernel.FirstFoot
