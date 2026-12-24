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

theorem curvature_anti : AntitoneOn curvature (Ioi 0) := by
  intro x hx y hy hxy
  have px := show 0 < x from hx
  have py := show 0 < y from hy
  unfold curvature
  refine mul_le_mul (force_anti hx hy hxy) ?_ (by positivity) (force_pos hx).le
  have h := sinh_le_sinh.mpr (show x/2 ≤ y/2 by linarith)
  gcongr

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

theorem response_convex {b : ℝ} (hb : 0 ≤ b) : ConvexOn ℝ (Ioi b) (response b) := by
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
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := d)
    (f'' := fun x => curvature (x-b)-curvature (x+b)) (convex_Ioi _)
    (fun x hx => (d1 x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d1 x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (d2 x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have h : b < x := interior_subset hx
  exact sub_nonneg.mpr (curvature_anti (sub_pos.mpr h) (show 0 < x+b by linarith) (by linarith))

private theorem spread {b x r s : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : r < s)
    (hx : b < x-s) :
    response b (x-r) + response b (x+r) ≤ response b (x-s) + response b (x+s) := by
  have h := response_convex hb
  have hs0 := hr.trans_lt hs
  let p := (s+r)/(2*s)
  let q := (s-r)/(2*s)
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hs.le) (by positivity)
  have ht : p+q = 1 := by unfold p q; field_simp; ring
  have hy : b < x+s := by linarith
  have h1 := h.2 hx hy hp hq ht
  have h2 := h.2 hx hy hq hp (by linarith)
  simp only [smul_eq_mul] at h1 h2
  rw [show p*(x-s)+q*(x+s) = x-r by unfold p q; field_simp; ring] at h1
  rw [show q*(x-s)+p*(x+s) = x+r by unfold p q; field_simp; ring] at h2
  linarith only [h1,h2, congrArg (fun z => z * (response b (x-s)+response b (x+s))) ht]

theorem response_pair {a b x r s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hr : 0 ≤ r) (hs : r < s) (hx : b < |x|-s) :
    response a (x-r) + response a (x+r) ≤ response b (x-s) + response b (x+s) := by
  have hg : ∀ z : ℝ, b < z-s →
      response a (z-r) + response a (z+r) ≤ response b (z-s) + response b (z+s) := by
    intro z hz
    exact (spread ha hr hs (hab.trans_lt hz)).trans
      (add_le_add (response_mono ha hab hz) (response_mono ha hab (by linarith)))
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    exact hg x hx
  · rw [abs_of_nonpos h] at hx
    have he := hg (-x) hx
    rw [show -x-r = -(x+r) by ring, show -x+r = -(x-r) by ring,
      show -x-s = -(x+s) by ring, show -x+s = -(x-s) by ring,
      response_even, response_even, response_even, response_even] at he
    linarith

end
end HeatKernel.FirstFoot
