/-
Supporting real inequalities for rank-one.tex. This file treats the radial
maximum calculation and the step from a concave cost to the four distances.
It assumes the differential and metric hypotheses stated in each declaration.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Real Set
namespace HeatKernel.RankOne

/-- The slope estimate at a positive maximum of the second derivative.
Only an upper bound on the second derivative and the endpoint value enter. -/
theorem slope {w p : ℝ → ℝ} {r M : ℝ} (hr : 0 < r) (h0 : w 0 = 0)
    (hw : ∀ x : ℝ, HasDerivAt w (p x) x) (hp : Differentiable ℝ p)
    (hv : ∀ x ∈ Ioo 0 r, deriv p x ≤ M) :
    p r ≤ w r / r + r * M / 2 := by
  let F := fun x : ℝ => w x + x^2 * M / 2 - x * p x
  have hF (x : ℝ) : HasDerivAt F (x * (M - deriv p x)) x := by
    have h := ((hw x).add (((hasDerivAt_pow 2 x).mul_const M).div_const 2)).sub
      ((hasDerivAt_id' x).mul (hp x).hasDerivAt)
    apply h.congr_deriv
    norm_num [Pi.pow_apply]
    ring
  have hm : MonotoneOn F (Icc 0 r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x * (M - deriv p x))
      (convex_Icc _ _) (fun x _ => (hF x).continuousAt.continuousWithinAt)
      (fun x _ => (hF x).hasDerivWithinAt) ?_
    rw [interior_Icc]
    exact fun x hx => mul_nonneg hx.1.le (sub_nonneg.mpr <| hv x hx)
  have h := hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  simp [F, h0] at h
  field_simp
  linarith

/-- The two trigonometric inequalities in the maximum calculation. -/
theorem trig {r : ℝ} (hr : 0 < r) (hd : r < π / 2) :
    r * (cos r / sin r) ≤ 1 ∧
    3 * (cos r / sin r) / r ≤ 1 + 3 * (cos r / sin r)^2 := by
  let F := fun x : ℝ => x * (1 + 2 * cos x ^ 2) - 3 * sin x * cos x
  have hF (x : ℝ) : HasDerivAt F (4 * sin x * (sin x - x * cos x)) x := by
    have h := ((hasDerivAt_id' x).mul
      ((((hasDerivAt_cos x).pow 2).const_mul 2).const_add 1)).sub
        (((hasDerivAt_sin x).const_mul 3).mul (hasDerivAt_cos x))
    apply h.congr_deriv
    norm_num [Pi.pow_apply]
    nlinarith [sin_sq_add_cos_sq x]
  have aux (x : ℝ) (hx : 0 < x) (hx' : x < π / 2) : x * cos x < sin x := by
    have h := lt_tan hx hx'
    rw [tan_eq_sin_div_cos] at h
    exact (lt_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith, hx'⟩)).mp h
  have hm : MonotoneOn F (Icc 0 r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => 4 * sin x * (sin x - x * cos x))
      (convex_Icc _ _) (fun x _ => (hF x).continuousAt.continuousWithinAt)
      (fun x _ => (hF x).hasDerivWithinAt) ?_
    rw [interior_Icc]
    intro x hx
    have hx' := hx.2.trans hd
    exact mul_nonneg (mul_nonneg (by norm_num)
      (sin_pos_of_pos_of_lt_pi hx.1 (by linarith)).le) (sub_nonneg.mpr (aux x hx.1 hx').le)
  have h := hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr.le
  simp [F] at h
  have hs := sin_pos_of_pos_of_lt_pi hr (by linarith)
  constructor
  · field_simp
    exact (aux r hr hd).le
  · field_simp
    nlinarith [congrArg (fun x => r*x) (sin_sq_add_cos_sq r)]

/-- All potentially singular terms from a single cotangent, after
multiplication by sin(r)^2. Reflection gives the other endpoint. -/
theorem reaction {r M w p : ℝ} (hr : 0 < r) (hd : r < π / 2)
    (hm : 0 ≤ M) (hw : 0 ≤ w) (hp : p ≤ w / r + r * M / 2) :
    -3*M + 6*(cos r / sin r)*p - 2*(1 + 3*(cos r / sin r)^2)*w ≤ 0 := by
  obtain ⟨ha,hb⟩ := trig hr hd
  have hc := div_nonneg (cos_pos_of_mem_Ioo ⟨by linarith, hd⟩).le
    (sin_pos_of_pos_of_lt_pi hr (by linarith)).le
  have H := mul_le_mul_of_nonneg_left hp hc
  rw [show cos r / sin r * (w / r + r * M / 2) =
      3 * (cos r / sin r) / r * w / 3 + r * (cos r / sin r) * M / 2 by ring] at H
  linarith [mul_le_mul_of_nonneg_right ha hm, mul_le_mul_of_nonneg_right hb hw]

/-- Concavity on the half-line implies the cost inequality under the
squared-distance parallelogram bound. -/
theorem four_distances {F : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) F)
    (hm : MonotoneOn F (Ici 0)) (h0 : F 0 = 0)
    {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : u + v ≤ 2 * (x+y)) : F u + F v ≤ 2*(F x + F y) := by
  have mid := hf.2 (show u ∈ Ici (0:ℝ) from hu) (show v ∈ Ici (0:ℝ) from hv)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at mid
  have cmp := hm (show (1:ℝ)/2*u + 1/2*v ∈ Ici 0 from show (0:ℝ) ≤ 1/2*u + 1/2*v by linarith)
    (show x+y ∈ Ici 0 from add_nonneg hx hy) (by linarith)
  suffices F (x+y) ≤ F x + F y by linarith
  by_cases hz : x+y = 0
  · rw [hz, show x = 0 by linarith, show y = 0 by linarith, h0]
    simp
  have hs : 0 < x+y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hz)
  have part (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = x+y) :
      a/(x+y) * F (x+y) ≤ F a := by
    have h := hf.2 (show x+y ∈ Ici 0 from hs.le) (self_mem_Ici (a := (0:ℝ)))
      (div_nonneg ha hs.le) (div_nonneg hb hs.le) (by rw [← add_div, he, div_self hz])
    simpa [smul_eq_mul, h0, div_mul_cancel₀ _ hz] using h
  have h := add_le_add (part x y hx hy rfl) (part y x hy hx (add_comm y x))
  rwa [← add_mul, ← add_div, div_self hz, one_mul] at h

#print axioms slope
#print axioms trig
#print axioms reaction
#print axioms four_distances
end HeatKernel.RankOne
