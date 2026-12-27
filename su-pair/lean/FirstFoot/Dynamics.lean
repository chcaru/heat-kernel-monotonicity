/-
From the zero motion (11)–(12) and logarithmic field (7) to the full
weighted inequality (27), with no assumed reflection or gap estimates.
-/
import FirstFoot.FourVelocity
import FirstFoot.FourPair
import FirstFoot.Reduction

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

variable {T : ℝ} {g : ℤ → ℝ}

theorem velocity_pair (m : Motion 4) (ht : 0 < T) :
    (m.u T 0 + m.u T 3)/2 ≤ 1/6 := by
  have hf (t : ℝ) (h : 0 < t) : m.F t 1 + m.F t 2 ≤ 0 := by
    have hc := (m.field t h).block forceInteraction (m.row t h)
      (by decide) (by decide) ((m.ordered t h).lower 1 3 rfl (by decide))
    norm_num [sum_Ico_eq_sum_range, sum_range_succ] at hc
    linarith
  have hd : Tendsto (fun t => (m.X t 1 + m.X t 2) / t) atTop (𝓝 2) := by
    simpa only [add_div, one_add_one_eq_two] using
      (m.flat 1 (by decide) (by decide)).add (m.flat 2 (by decide) (by decide))
  have hv := terminal_slope (x := fun s => m.X s 1 + m.X s 2)
    (v := fun s => m.v s 1 + m.v s 2) ht hd
    (fun t h => (m.velocity 1 t h).fun_add (m.velocity 2 t h))
    (fun t h => (m.accel 1 t h).fun_add (m.accel 2 t h)) hf
  have hu := m.u_total ht
  have ht' := m.turn.le_foot
  norm_num [sum_range_succ, u, baseSpeed, foot] at hu ht' ⊢
  linarith

theorem residual_pair (m : Motion 4) (ht : 0 < T) (hg : Field signedBose (m.X T) (correction g)) :
    m.residual T g 0 + m.residual T g 3 ≤
      3/16 * (cosh (spanGap 4 (m.X T)/2) / sinh (spanGap 4 (m.X T)/2)) := by
  have hr := m.row T ht
  have hp := hr.four_pair hg (m.outerOrder T ht) (m.four_bounds ht).le
  rw [coth_bose hr.span_pos]
  norm_num [residual]
  linarith only [m.velocity_pair ht, hp]

theorem shortControl (m : Motion 4) (ht : 0 < T)
    (hg : Field signedBose (m.X T) (correction g)) :
    ShortControl (spanGap 4 (m.X T)) (gap (m.X T)) (m.residual T g) :=
  ⟨m.four_bounds ht, m.residual_inner ht hg, m.residual_pair ht hg⟩

variable {n : ℕ} (m : Motion n)

theorem control (ht : 0 < T) (hg : Field signedBose (m.X T) (correction g)) :
    m.X T ((n-2:ℕ):ℤ) - m.X T ((1:ℕ):ℤ) < m.X T ((1:ℕ):ℤ) - m.X T ((0:ℕ):ℤ) →
      n = 4 ∧ ShortControl (m.X T ((n-2:ℕ):ℤ) - m.X T ((1:ℕ):ℤ))
        (m.X T ((1:ℕ):ℤ) - m.X T ((0:ℕ):ℤ)) (m.residual T g) := by
  have hn := m.degree
  rw [show ((n-2:ℕ):ℤ) = n-2 by omega, Nat.cast_one, Nat.cast_zero]
  intro hw
  have h := m.degree_four ht hw
  subst n
  exact ⟨rfl, m.shortControl ht hg⟩

/-- All periods, all times. The force law and its endpoint data are in
Motion. The only other inputs are the logarithmic series, the allowed
range of the integration variable, and the kernel properties. -/
theorem weighted {K : ℝ → ℝ} {x : ℝ} (ht : 0 < T)
    (hg : Field signedBose (m.X T) (correction g))
    (hx : InStrip n T (fun i : ℕ => m.X T i) x) (hk : RatioKernel T K) :
    0 ≤ ∑ i ∈ range n, K (m.X T i - x) * m.residual T g i :=
  pointwise (m.sites ht) hx hk (m.signs ht hg) (m.control ht hg)

end Motion

end
end HeatKernel.FirstFoot
