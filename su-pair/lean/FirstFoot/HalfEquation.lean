/-
Split the force sum without identifying a midpoint with a pair.
-/
import FirstFoot.HalfRow

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

variable {n m j i : ℕ} {T : ℝ} {X Y F G : ℤ → ℝ}

theorem fold_range (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range n, f k =
      ∑ k ∈ range (n/2), (f k+f (n-1-k)) +
        (if n%2=1 then f (n/2) else 0) := by
  have he := sum_range_add f (n-n/2) (n/2)
  rw [Nat.sub_add_cancel (by omega : n/2 ≤ n), ← sum_range_reflect
    (fun k => f (n-n/2+k))] at he
  have hg : ∑ k ∈ range (n/2), f (n-n/2+(n/2-1-k)) =
      ∑ k ∈ range (n/2), f (n-1-k) := by
    exact sum_congr rfl fun k hk => congrArg f (by rw [mem_range] at hk; omega)
  rw [he,hg,sum_add_distrib]
  split
  · rw [show n-n/2=n/2+1 by omega,sum_range_succ]; ring
  · rw [show n-n/2=n/2 by omega,add_zero]

def core (q : ℕ) (T : ℝ) (X : ℤ → ℝ) (x : ℝ) :=
  ∑ k ∈ range q, duo T x (X k)

theorem Sym.force_sum (a : Sym n T X) (ha : ForceLaw X F) (ht : 0 < T) (i : ℕ) :
    F i = core (n/2) T X (X i) + (if n%2=1 then wf T (T-X i) else 0) := by
  rw [← a.eqn ha ht i,fold_range,core]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    rw [a.reflected k (by rw [mem_range] at hk; omega),
      show 2*T-X k-X i=2*T-(X k+X i) by ring,reflect,duo]
    ring
  · split_ifs with ho
    · rw [a.middle ho]
    · rfl

end Interlace

end
end HeatKernel.FirstFoot
