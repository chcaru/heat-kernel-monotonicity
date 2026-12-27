/-
Uniform summable majorants for families of rapidly decaying
Laurent coefficients, with a specified limit in winding one.
-/
import FirstFoot.SharpLimit
import FirstFoot.RadialAnchor

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

variable {c v y a b u w : ℝ} {d r k : ℕ} {P Q : ℝ → Coeff}

def Bound (P : ℝ → Coeff) (b : ℝ) :=
  Tendsto (fun t => P t 1) atTop (𝓝 b) ∧
    ∃ V : Coeff, Summable V ∧ ∀ᶠ t in atTop, Rapid (P t) ∧ ∀ j, |P t j| ≤ V j

theorem Bound.regular (h : Bound P b) : ∀ᶠ t in atTop, Rapid (P t) := by
  obtain ⟨_,_,he⟩ := h.2
  exact he.mono fun _ ht => ht.1

theorem Bound.zero : Bound (fun _ => 0) 0 := by
  refine ⟨tendsto_const_nhds,0,summable_zero,Eventually.of_forall fun _ => ⟨?_,?_⟩⟩
  · intro x
    rw [show stretch x 0 = 0 by funext i; simp [stretch]]
    exact summable_zero
  intro j
  simp

theorem Bound.add (h : Bound P b) (g : Bound Q w) :
    Bound (fun t => P t + Q t) (b+w) := by
  obtain ⟨U,hU,hu⟩ := h.2
  obtain ⟨V,hV,hv⟩ := g.2
  refine ⟨h.1.add g.1,U+V,hU.add hV,?_⟩
  filter_upwards [hu,hv] with t ht hs
  exact ⟨rapid_add ht.1 hs.1,fun j => (abs_add_le _ _).trans (add_le_add (ht.2 j) (hs.2 j))⟩

theorem Bound.scale (h : Bound P b) {A : ℝ → ℝ} (ha : Tendsto A atTop (𝓝 a)) :
    Bound (fun t => A t • P t) (a*b) := by
  obtain ⟨U,hU,hu⟩ := h.2
  refine ⟨ha.mul h.1,_,hU.mul_left (|a|+1),?_⟩
  filter_upwards [hu,ha.abs.eventually_lt_const (show |a| < |a|+1 by linarith)] with t ht hs
  refine ⟨rapid_smul ht.1 _,fun j => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul hs.le (ht.2 j) (abs_nonneg _) (by positivity)

theorem product_bound {p q U V : Coeff} (hu : Summable U) (hv : Summable V)
    (hp : ∀ j, |p j| ≤ U j) (hq : ∀ j, |q j| ≤ V j) (k : ℤ) :
    |conv p q k| ≤ conv U V k := by
  have he (j : ℤ) : ‖p j * q (k-j)‖ ≤ U j * V (k-j) := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hp j) (hq _) (abs_nonneg _) ((abs_nonneg _).trans (hp _))
  have hs := (conv_sum hu hv k).summable
  rw [← Real.norm_eq_abs,conv,conv]
  have hh := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he hs
  exact (norm_tsum_le_tsum_norm hh).trans (hh.tsum_le_tsum he hs)

theorem Bound.remainder (h : Bound P b) (g : Bound Q w)
    {A : ℝ → ℝ} (ha : Tendsto A atTop (𝓝 0)) :
    Bound (fun t => A t • conv (P t) (Q t)) 0 := by
  obtain ⟨U,hU,hu⟩ := h.2
  obtain ⟨V,hV,hv⟩ := g.2
  constructor
  · have hh := ha.abs.mul_const (conv U V 1)
    rw [abs_zero,zero_mul] at hh
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [hu,hv] with t ht hs
    rw [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (product_bound hU hV ht.2 hs.2 _) (abs_nonneg _)
  refine ⟨conv U V,conv_summable hU hV,?_⟩
  filter_upwards [hu,hv,ha.abs.eventually_lt_const (by simp : |(0:ℝ)| < 1)] with t ht hs he
  refine ⟨rapid_smul (rapid_conv ht.1 hs.1) _,fun j => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) he.le).trans (product_bound hU hV ht.2 hs.2 _)

end
end HeatKernel.FirstFoot.FootCurvature
