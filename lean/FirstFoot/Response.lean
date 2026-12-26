/-
An outside source and its reflection. When the two test radii move
towards that source, the sum of the two force differences increases.
All arguments in the convexity calculation are strictly positive.
-/
import FirstFoot.Contributions

open Finset Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def curvature (x : ℝ) := force x * (1 + 3 / sinh (x/2)^2)

theorem stiffness_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt stiffness (-curvature x) x := by
  have h := ((hasDerivAt_id' x).div_const 2).sinh
  have hs : 0 < sinh (x/2) := by positivity
  have hd := (((h.fun_pow 2).const_mul 2).const_add 3).div
    ((h.fun_pow 4).const_mul 2) (by dsimp; positivity)
  apply hd.congr_deriv
  unfold curvature force
  norm_num
  field_simp
  ring

theorem curvature_strict : StrictAntiOn curvature (Ioi 0) := by
  intro x hx y hy hxy
  have px := show 0 < x from hx
  have py := show 0 < y from hy
  unfold curvature
  refine mul_lt_mul_of_le_of_lt_of_pos_of_nonneg (force_anti hx hy hxy.le) ?_
    (force_pos hy) (by positivity)
  have h := sinh_lt_sinh.mpr (show x/2 < y/2 by linarith)
  gcongr

theorem curvature_anti : AntitoneOn curvature (Ioi 0) := curvature_strict.antitoneOn

/-- The force difference for offset b and signed source distance x. -/
def response (b x : ℝ) := force (x-b)-force (x+b)

@[simp] theorem response_even (b x : ℝ) : response b (-x) = response b x := by
  rw [response, response, show -x-b = -(x+b) by ring, show -x+b = -(x-b) by ring,
    force_neg, force_neg]
  ring

@[simp] theorem response_odd (b x : ℝ) : response (-b) x = -response b x := by
  unfold response
  rw [sub_neg_eq_add, ← sub_eq_add_neg, neg_sub]

theorem response_nonneg {b x : ℝ} (hb : 0 ≤ b) (hx : b < |x|) :
    0 ≤ response b x := by
  have ha : response b x = response b |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, response_even]
  rw [ha, response]
  exact sub_nonneg.mpr (force_anti (sub_pos.mpr hx) (show 0 < |x|+b by linarith) (by linarith))

theorem response_mono {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx : b < x) :
    response a x ≤ response b x := by
  unfold response
  exact sub_le_sub
    (force_anti (sub_pos.mpr hx) (sub_pos.mpr (hab.trans_lt hx)) (by linarith))
    (force_anti (show 0 < x+a by linarith) (show 0 < x+b by linarith) (by linarith))

theorem response_strictConvex {b : ℝ} (hb : 0 < b) :
    StrictConvexOn ℝ (Ioi b) (response b) := by
  let d := fun x => -stiffness (x-b) - -stiffness (x+b)
  have d1 (x : ℝ) (hx : b < x) : HasDerivAt (response b) (d x) x := by
    have hm := (force_deriv (sub_pos.mpr hx)).comp x ((hasDerivAt_id' x).sub_const b)
    have hp := (force_deriv (show 0 < x+b by linarith)).comp x ((hasDerivAt_id' x).add_const b)
    apply (hm.fun_sub hp).congr_deriv
    simp [d]
  have d2 (x : ℝ) (hx : b < x) :
      HasDerivAt d (curvature (x-b)-curvature (x+b)) x := by
    have hm := (stiffness_deriv (sub_pos.mpr hx)).comp x ((hasDerivAt_id' x).sub_const b)
    have hp := (stiffness_deriv (show 0 < x+b by linarith)).comp x ((hasDerivAt_id' x).add_const b)
    apply (hm.neg.fun_sub hp.neg).congr_deriv
    simp
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi _)
    (fun x hx => (d1 x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have h : b < x := hx
  have he : deriv (response b) =ᶠ[𝓝 x] d := by
    filter_upwards [lt_mem_nhds h] with y hy
    exact (d1 y hy).deriv
  change 0 < deriv (deriv (response b)) x
  rw [he.deriv_eq,(d2 x h).deriv]
  exact sub_pos.mpr (curvature_strict (sub_pos.mpr h) (show 0 < x+b by linarith) (by linarith))

theorem spread_strict {b x r s : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (hs : r < s)
    (hx : b < x-s) :
    response b (x-r) + response b (x+r) < response b (x-s) + response b (x+s) := by
  have h := response_strictConvex hb
  have hs0 := hr.trans_lt hs
  let p := (s+r)/(2*s)
  let q := (s-r)/(2*s)
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 < q := div_pos (sub_pos.mpr hs) (by positivity)
  have ht : p+q = 1 := by unfold p q; field_simp; ring
  have hy : b < x+s := by linarith
  have h1 := h.2 hx hy (by linarith : x-s ≠ x+s) hp hq ht
  have h2 := h.2 hx hy (by linarith : x-s ≠ x+s) hq hp (by linarith)
  simp only [smul_eq_mul] at h1 h2
  rw [show p*(x-s)+q*(x+s) = x-r by unfold p q; field_simp; ring] at h1
  rw [show q*(x-s)+p*(x+s) = x+r by unfold p q; field_simp; ring] at h2
  linarith only [h1,h2, congrArg (fun z => z * (response b (x-s)+response b (x+s))) ht]

theorem response_pair_strict {a b x r s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr : 0 ≤ r) (hs : r < s) (hx : b < |x|-s) :
    response a (x-r) + response a (x+r) < response b (x-s) + response b (x+s) := by
  have hg : ∀ z : ℝ, b < z-s →
      response a (z-r) + response a (z+r) < response b (z-s) + response b (z+s) := by
    intro z hz
    exact (spread_strict ha hr hs (hab.trans_lt hz)).trans_le
      (add_le_add (response_mono ha.le hab hz) (response_mono ha.le hab (by linarith)))
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    exact hg x hx
  · rw [abs_of_nonpos h] at hx
    have he := hg (-x) hx
    rw [show -x-r = -(x+r) by ring, show -x+r = -(x-r) by ring,
      show -x-s = -(x+s) by ring, show -x+s = -(x-s) by ring,
      response_even, response_even, response_even, response_even] at he
    linarith

theorem response_convex {b : ℝ} (hb : 0 ≤ b) : ConvexOn ℝ (Ioi b) (response b) := by
  rcases hb.eq_or_lt with h|h
  · subst b
    have h0 : response 0 = fun _ => 0 := by funext x; simp [response]
    rw [h0]
    exact convexOn_const _ (convex_Ioi _)
  exact (response_strictConvex h).convexOn

theorem response_pair {a b x r s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hr : 0 ≤ r) (hs : r < s) (hx : b < |x|-s) :
    response a (x-r) + response a (x+r) ≤ response b (x-s) + response b (x+s) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    have h₀ : b < |x-s| := by
      rcases le_total 0 x with hx'|hx'
      · rw [abs_of_nonneg hx'] at hx
        exact hx.trans_le (le_abs_self _)
      rw [abs_of_nonpos hx'] at hx
      linarith only [hx,hr,hs,neg_le_abs (x-s)]
    have h₁ : b < |x+s| := by
      rcases le_total 0 x with hx'|hx'
      · rw [abs_of_nonneg hx'] at hx
        linarith only [hx,hr,hs,le_abs_self (x+s)]
      rw [abs_of_nonpos hx'] at hx
      linarith only [hx,neg_le_abs (x+s)]
    have h0 : response 0 = fun _ => 0 := by funext z; simp [response]
    rw [h0,zero_add]
    exact add_nonneg (response_nonneg hab h₀) (response_nonneg hab h₁)
  exact (response_pair_strict h hab hr hs hx).le

end
end HeatKernel.FirstFoot
