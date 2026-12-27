/-
The triangular correction for the second extra derivative is
of lower polynomial degree, hence vanishes in the normalized limit.
-/
import FootCurvature.Border
import FootCurvature.Triangular

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

open Radial Sharp

variable {d r : ℕ} {v : ℝ}

theorem adjust_at (w : Orders (d+1)) (σ : ℕ) (t x : ℝ)
    (hr : r ≤ d+2) :
    bordered w σ t x (adjusted σ t x r) =
      bordered w σ t x (pureColumn σ 0 t x r) +
      (r:ℝ)*((r:ℝ)-1)*t*bordered w σ t x (pureColumn σ 0 t x (r-2)) :=
  convert_row σ t x r _ (fun _ hj => repeated _ _ _ _ (by omega))

theorem adjust_low (w : Orders (d+1)) (σ : ℕ) (t x : ℝ) (hd : 0 < d)
    (hr : r < d+2) :
    bordered w σ t x (adjusted σ t x r) =
      bordered w σ t x (pureColumn σ 0 t x r) := by
  have hz : bordered w σ t x (pureColumn σ 0 t x (r-2)) = 0 :=
    repeated w σ t x (by omega)
  rw [adjust_at w σ t x hr.le,hz,mul_zero,add_zero]

theorem inner_response (σ : ℕ) (hv : 0 < v) (hv' : v < 1) (w : Orders (d+1))
    (hd : 0 < d) (hr : d ≤ r) (hr' : r ≤ d+2) :
    Response (1-v) 0
      (fun t x => (t⁻¹)^r * bordered w σ t (v*t+x) (pureColumn σ 0 t (v*t+x) r)) 0
      (amplitude σ r * traceTerm w) := by
  have hh := adjusted_response σ hv hv' w hd hr
  rcases hr'.eq_or_lt with he|he
  · subst r
    have hl := (adjusted_response σ hv hv' w hd le_rfl).scalar
      (tendsto_inv_atTop_zero.const_mul (-(↑(d+2:ℕ):ℝ)*((↑(d+2:ℕ):ℝ)-1)))
    have ha := hh.add hl
    simp only [mul_zero,zero_mul,add_zero] at ha
    apply ha.agree
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    intro x
    rw [adjust_at w σ t (v*t+x) (le_refl (d+2)),Nat.add_sub_cancel,
      adjust_low w σ _ _ hd (show d < d+2 by omega),pow_add,mul_add]
    field_simp
    ring
  apply hh.agree
  exact Eventually.of_forall fun t x => by rw [adjust_low w σ _ _ hd he]

end
end HeatKernel.FirstFoot.FootCurvature
