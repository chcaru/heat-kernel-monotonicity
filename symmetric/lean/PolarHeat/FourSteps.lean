/-
Taylor control along an interval by four applications of the mean value bound.
-/
import PolarHeat.BackwardBound

open Filter Real Set
open scoped Topology ContDiff

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → F} {x v : E}

lemma bounded_slope {f g : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C) (h : ∀ t, HasDerivAt f (g t) t)
    (hz : f 0 = 0) (hg : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ C) :
    ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ C := by
  intro t ht
  have hh := slope_bound ht.1 (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => h x) (fun x hx => hg x ⟨hx.1.le,hx.2.le.trans ht.2⟩)
  rw [hz,sub_zero,sub_zero] at hh
  exact hh.trans (mul_le_of_le_one_right hc ht.2)

lemma four_steps {p q r s a : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ t, HasDerivAt p (q t) t) (hq : ∀ t, HasDerivAt q (r t) t)
    (hr : ∀ t, HasDerivAt r (s t) t) (hs : ∀ t, HasDerivAt s (a t) t)
    (h : ∀ t, |a t| ≤ C) :
    |p 1 - p 0 - q 0 - r 0 / 2 - s 0 / 6| ≤ C := by
  let A := fun t => s t - s 0
  let B := fun t => r t - r 0 - s 0 * t
  let D := fun t => q t - q 0 - r 0 * t - s 0 / 2 * t^2
  let H := fun t => p t - p 0 - q 0 * t - r 0 / 2 * t^2 - s 0 / 6 * t^3
  have hA : ∀ t, HasDerivAt A (a t) t := fun t => (hs t).sub_const _
  have hB : ∀ t, HasDerivAt B (A t) t := by
    intro t
    simpa only [mul_one] using! ((hr t).sub_const (r 0)).fun_sub
      ((hasDerivAt_id' t).const_mul (s 0))
  have hD : ∀ t, HasDerivAt D (B t) t := by
    intro t
    convert! (((hq t).sub_const (q 0)).fun_sub ((hasDerivAt_id' t).const_mul (r 0))).fun_sub
      (((hasDerivAt_id' t).pow 2).const_mul (s 0 / 2)) using 1
    dsimp [B]
    ring
  have hH : ∀ t, HasDerivAt H (D t) t := by
    intro t
    convert! ((((hp t).sub_const (p 0)).fun_sub ((hasDerivAt_id' t).const_mul (q 0))).fun_sub
      (((hasDerivAt_id' t).pow 2).const_mul (r 0 / 2))).fun_sub
      (((hasDerivAt_id' t).pow 3).const_mul (s 0 / 6)) using 1
    dsimp [D]
    ring
  have ha := bounded_slope hc hA (by simp [A]) (fun t _ => h t)
  have hb := bounded_slope hc hB (by simp [B]) ha
  have hd := bounded_slope hc hD (by simp [D]) hb
  simpa [H] using bounded_slope hc hH (by simp [H]) hd 1 (right_mem_Icc.mpr zero_le_one)
end
end PolarHeat.Stratum
