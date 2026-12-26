/-
The nearest forces telescope. The initial speeds bound the remaining impulse.
-/
import FirstFoot.SiteVelocity

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {n h : ℕ} {edge : ℕ} (m : Motion n edge) {T : ℝ} {i : ℤ}

def leftSum (h : ℕ) (X : ℤ → ℝ) := ∑ i ∈ range (h+1), X i

theorem left_deriv (h : ℕ) (ht : 0 < T) :
    HasDerivAt (fun t => leftSum h (m.v t)) (leftSum h (m.F T)) T :=
  HasDerivAt.fun_sum (u := range (h+1)) (A := fun i t => m.v t i)
    (A' := fun i => m.F T i) fun i _ => m.accel i T ht

theorem left_initial (p : ℕ) :
    (n:ℝ)*(∑ i ∈ range p, m.v 0 i) = (p:ℝ)^2 + 2*p*m.turn.val := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := m.degree; omega)
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, mul_add, ih, m.initial,baseSpeed,mul_div_cancel₀ _ hn]
    push_cast
    ring

variable (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3)
include hh

theorem left_upper (ht : 0 < T) : leftSum h (m.v T) ≤ (h:ℝ)+1 := by
  unfold leftSum
  calc
    _ ≤ ∑ _ ∈ range (h+1), (1:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      rw [mem_range] at hi
      exact m.left_limit ht (by omega) (by omega)
    _ = _ := by simp

theorem left_remaining (ht : 0 < T) : (h:ℝ)+1-leftSum h (m.v T) ≤ n/4 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh₀ : leftSum h (m.v 0) ≤ leftSum h (m.v T) := by
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    exact m.left_velocity (i := i) (by omega) (by omega) Set.self_mem_Ici ht.le ht.le
  have he : (n:ℝ)*leftSum h (m.v 0) = ((h:ℝ)+1)^2 + 2*(h+1)*m.turn.val := by
    unfold leftSum
    simpa only [Nat.cast_add, Nat.cast_one] using m.left_initial (h+1)
  apply le_of_mul_le_mul_left _ hn
  linarith only [he, mul_le_mul_of_nonneg_left hh₀ hn.le,
    mul_pos (show 0 < (h:ℝ)+1 by positivity) m.turn.pos, sq_nonneg ((n:ℝ)/2-(h+1))]

theorem left_accel (ht : 0 < T) :
    force (smallGap h (m.X T))-force (largeGap (m.X T)) ≤ leftSum h (m.F T) := by
  let f := fun i : ℕ => force (spacing (m.X T) i)
  have he : force (smallGap h (m.X T))-force (largeGap (m.X T)) =
      ∑ i ∈ range (h+1), (f (i+1)-f i) := by
    rw [sum_range_sub]
    simp only [smallGap,largeGap,f,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  rw [he]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  have hb := (m.left_site ht (i := i) (by omega) (by omega)).bound forceInteraction
    (m.row T ht).strict (m.field T ht)
  simpa only [f, spacing, Nat.cast_add, Nat.cast_one,add_sub_cancel_right] using hb

end Motion

end
end HeatKernel.FirstFoot
