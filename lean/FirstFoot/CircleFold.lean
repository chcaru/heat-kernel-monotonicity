/-
Grouping a weighted sum on the whole integer line into a sum over one
period. The coefficients b can have either sign.
-/
import FirstFoot.CircleComparison
import FirstFoot.Dynamics

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n : ℕ} {T c : ℝ} {X : ℤ → ℝ}

theorem PeriodRow.circle_sum (hr : PeriodRow n T X) (hc : Circle.Valid c)
    (x : ℝ) (b : ℕ → ℝ) :
    ∑' i : ℤ, Circle.k c (X i-x) * b (i%n).toNat =
      ∑ i ∈ range n, Circle.K T c (X i-x) * b i := by
  have hn : 0 < n := by have := hr.degree; omega
  have ht : 0 < T := by linarith only [hr.period_pos]
  letI : NeZero n := ⟨hn.ne'⟩
  let e : Fin n × ℤ ≃ ℤ := (Equiv.prodComm (Fin n) ℤ).trans (Int.divModEquiv n).symm
  let f := fun p : Fin n × ℤ => Circle.k c (X (p.1:ℕ)-x+p.2*(2*T)) * b p.1
  have hs : Summable f := by
    refine summable_abs_iff.mp ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr
      ⟨fun i => ?_,(hasSum_fintype _).summable⟩)
    exact ((hc.series ht (X (i:ℕ)-x)).mul_right (b i)).abs
  rw [← e.tsum_eq (fun i : ℤ => Circle.k c (X i-x)*b (i%n).toNat)]
  calc
    _ = ∑' p, f p := by
      refine tsum_congr fun p => ?_
      change Circle.k c (X (p.2*n+↑(p.1:ℕ))-x) * b ((p.2*n+↑(p.1:ℕ))%n).toNat = _
      rw [add_comm (p.2*(n:ℤ)),hr.shift_int,Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast p.1.isLt),
        Int.toNat_natCast]
      unfold f
      congr 2
      ring
    _ = _ := by
      rw [hs.tsum_prod,tsum_fintype,← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => ((hc.sum ht (X (i:ℕ)-x)).mul_right (b i)).tsum_eq

/-- The full weighted inequality with no kernel hypotheses. -/
theorem Motion.weighted_circle (m : Motion n) (ht : 0 < T) {g : ℤ → ℝ}
    (hg : Field signedBose (m.X T) (correction g)) {x θ : ℝ}
    (hx : InStrip n T (fun i : ℕ => m.X T i) x) (hθ : θ ∈ Set.Ico 0 π) :
    0 ≤ ∑ i ∈ range n, Circle.K T (cos θ) (m.X T i-x) * m.residual T g i :=
  m.weighted ht hg hx ((Circle.valid_cos hθ).kernel ht)

end
end HeatKernel.FirstFoot
