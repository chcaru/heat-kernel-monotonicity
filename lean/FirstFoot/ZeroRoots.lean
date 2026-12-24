/-
The Gaussian determinant determines its label origin even before fixing its overall sign.
-/
import FirstFoot.ZeroTrace

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {T y : ℝ} {m r σ : ℕ} {X : ℤ → ℝ}

structure Roots (m r σ : ℕ) (y : ℝ) (ht : 0 < T) (X : ℤ → ℝ) : Prop where
  row : OrderedLift (m+r) T X
  product : ∃ b : ℝ, b ≠ 0 ∧ raw m r σ ht y = b • (Tails.law (row.summable_odds ht) 0).mass

theorem roots_exist (m r σ : ℕ) (y : ℝ) (ht : 0 < T)
    (hr : OrderedLift (m+r) T X)
    (hz : ∀ i, (bank m (σ+1) y r).eval T (X i) = 0)
    (hn : ∃ x, (bank m (σ+1) y r).eval T x ≠ 0) :
    ∃ U : ℤ → ℝ, Roots m r σ y ht U := by
  let P := raw m r σ ht y
  have hp := raw_rapid m r σ ht y
  obtain ⟨x,hx⟩ := hn
  obtain ⟨U,hu,h0,hh⟩ := factor hr ht (entire hp 0) (rolls_series _ _)
    (multiplier m r σ ht y) (fun i => (shifted_zero _ _ _ _ _ _).mpr (hz i))
    ⟨pt x π,mt (shifted_zero _ _ _ _ _ _).mp hx⟩
  have hc : (value 0 P 0:ℂ) = series 0 P 0 := by simpa using value_cast hp 0 0
  refine ⟨U,hu,value 0 P 0,fun e => h0 (by rw [← hc,e,Complex.ofReal_zero]),?_⟩
  apply determine (c := 0) hp (rapid_smul (law_rapid _ _) _)
  intro z
  rw [Wronskians.value,hh,← hc,Complex.re_ofReal_mul,value_scale]
  rfl

namespace Roots

variable {ht : 0 < T} (h : Roots m r σ y ht X)

theorem radial_value (x : ℝ) :
    value 0 (raw m r σ ht y) x =
      value 0 (raw m r σ ht y) 0 * radial (h.row.summable_odds ht) 0 x := by
  obtain ⟨b,_,hb⟩ := h.product
  rw [hb,value_scale,value_scale]
  let hx := h.row.summable_odds ht
  change b*(canon hx 0 x).re = b*(canon hx 0 (0:ℝ)).re * _
  rw [canon_real,canon_real,radial_self,Complex.ofReal_re,Complex.ofReal_re,mul_one]

include h in
theorem nonzero : value 0 (raw m r σ ht y) 0 ≠ 0 := by
  obtain ⟨b,hb,he⟩ := h.product
  rw [he,value_scale]
  change b*(canon (h.row.summable_odds ht) 0 (0:ℝ)).re ≠ 0
  rwa [canon_real,radial_self,Complex.ofReal_re,mul_one]

include h in
theorem trace_sum :
    trace (m+r) X = ((m+r:ℕ)+2*r*y)*T := by
  let hx := h.row.summable_odds ht
  have he := value_period m r σ ht y 0
  rw [zero_add,mul_zero,exp_zero,mul_one,h.radial_value (2*T),mul_comm] at he
  have hh := mul_right_cancel₀ h.nonzero he
  have hi := congrArg (fun w => log |w|) hh
  simp only [abs_of_pos (radial_pos _ _ _),mult,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,abs_of_pos (exp_pos _),log_exp,difference] at hi
  rw [energy_shift h.row hx] at hi
  linarith only [hi]

end Roots

end ThetaRows

end
end HeatKernel.FirstFoot
