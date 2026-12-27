/-
Estimate the diagonal time derivative by the half-time value.
Only midpoint convexity and differentiability at the final time
are needed.
-/
import CommonRay.Differences

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

variable {t : ℝ}

theorem dyadic {f : ℝ → ℝ} {D : ℝ} (ht : 0 < t) (hd : HasDerivAt f D t)
    (hc : ∀ s, 0 < s → 2 * f ((s+t)/2) ≤ f s + f t) :
    (f t - f (t/2)) / (t/2) ≤ D := by
  let x := fun k : ℕ => t - (t/2)*(1/2:ℝ)^k
  have hx (k : ℕ) : x k < t := sub_lt_self _ (by positivity)
  have h0 : x 0 = t/2 := by unfold x; simp only [pow_zero,mul_one]; ring
  have hs (k : ℕ) : x (k+1) = (x k + t)/2 := by unfold x; rw [pow_succ]; ring
  have hp (k : ℕ) : 0 < x k := by
    induction k with
    | zero => rw [h0]; exact half_pos ht
    | succ k ih => rw [hs]; exact half_pos (add_pos ih ht)
  have hl : Tendsto x atTop (𝓝[<] t) := by
    have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall hx⟩
    simpa only [mul_zero,sub_zero] using (he.const_mul (t/2)).const_sub t
  have hl' := (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).comp hl
  apply ge_of_tendsto hl'
  refine Eventually.of_forall fun k => ?_
  rw [Function.comp_apply,slope_def_field,le_div_iff_of_neg (sub_neg.mpr (hx k))]
  induction k with
  | zero =>
    rw [h0]
    exact le_of_eq (by field_simp; ring)
  | succ k ih =>
    have hh := hc (x k) (hp k)
    rw [hs]
    linarith

theorem diagonal_rate (hn : 0 < n) (ht : 0 < t) :
    -deriv (fun s => density s (1:SU n)) t ≤ 2 * density (t/2) (1:SU n) / t := by
  have hd := (equation hn (canonical_frame ⟨0,hn⟩)).heat t ht 1
  rw [hd.deriv]
  have hh := dyadic ht hd (fun s hs => half_convex hn hs ht)
  have hp := density_pos hn ht (1:SU n)
  rw [div_le_iff₀ (half_pos ht)] at hh
  rw [le_div_iff₀ ht]
  linarith

end
end HeatKernel.FirstFoot.CommonRay
