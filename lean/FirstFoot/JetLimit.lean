/-
A common envelope for the truncated law and all its weighted derivatives.
-/
import FirstFoot.JetWindow

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

structure Limit (p : ℕ → ℤ → ℝ) (q : ℤ → ℝ) : Prop where
  rapid : Rapid q
  tends : ∀ k, Tendsto (fun n => p n k) atTop (𝓝 (q k))
  envelope : ∃ r : ℝ, 0 < r ∧ ∀ n k, ‖p n k‖ ≤ ‖q k‖ / r

namespace Limit

variable {p : ℕ → ℤ → ℝ} {q : ℤ → ℝ} (h : Limit p q)
include h

theorem weighted {f : ℤ → ℝ} (hf : Rapid (fun k => f k * q k)) :
    Limit (fun n k => f k * p n k) (fun k => f k * q k) := by
  refine ⟨hf,fun k => (h.tends k).const_mul _,?_⟩
  obtain ⟨r,hr,hb⟩ := h.envelope
  refine ⟨r,hr,fun n k => ?_⟩
  rw [norm_mul,norm_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hb n k) (norm_nonneg _)

theorem alt : Limit (fun n => twist (p n)) (twist q) :=
  h.weighted (f := fun k => (-1:ℝ)^k.natAbs) (rapid_twist h.rapid)

theorem diff : Limit (fun n => D (p n)) (D q) :=
  h.weighted (f := fun k => (k:ℝ)) (rapid_D h.rapid)

theorem total_limit : Tendsto (fun n => total (p n)) atTop (𝓝 (total q)) := by
  obtain ⟨r,_,hb⟩ := h.envelope
  exact tendsto_tsum_of_dominated_convergence
    ((sum_of_rapid h.rapid).norm.div_const r) h.tends (Eventually.of_forall hb)

end Limit

theorem law_limit {f : ℕ → IntegerLaw} (h : Active f) (ha : Rapid h.law.mass) :
    Limit (fun n => (partialLaw f n).mass) h.law.mass := by
  obtain ⟨r,hr,hs⟩ := h.survive
  refine ⟨ha,h.conv.entries,r,hr,fun n k => ?_⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ((partialLaw f n).positive k),
    abs_of_nonneg (h.law.positive k)]
  have hinc := (h.inc k).ge_of_tendsto ((h.conv.entries k).div hs hr.ne') n
  have hl : still f n ≤ 1 := by simpa [still] using h.still_anti (Nat.zero_le n)
  exact le_trans (le_div_self ((partialLaw f n).positive k) (h.still_pos n) hl) hinc

theorem trunc_limit {X : ℤ → ℝ} (h : Tails X) (x : ℝ) :
    Limit (fun n => twist (trunc X x n).mass) (twist (h.law x).mass) :=
  (law_limit (h.active x) (law_rapid h x)).alt

end Jets

end
end HeatKernel.FirstFoot
