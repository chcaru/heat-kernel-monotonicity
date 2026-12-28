/-
A cubic positivity test on a single comparison site, with its endpoint written in Bernstein form.
-/
import ClassicalGroups.NodeConditions

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def cubic (S T k U y : ℝ) :=
  (S-T*y)*(1+(1-y)*(2*k-k^2*y)) - U*(1-y)*(1-k*y)^2

def b0 (S k U : ℝ) := S*(1+2*k)-U
def b1 (S T k U : ℝ) := U*(1+2*k)-T*(1+2*k)-S*(2*k+k^2)
def b2 (S T k U : ℝ) := S*k^2+(T-U)*(2*k+k^2)

structure Positive (S T k U x : ℝ) : Prop where
  left : 0 < b0 S k U
  one : 0 < 3*b0 S k U+x*b1 S T k U
  two : 0 < 3*b0 S k U+2*x*b1 S T k U+x^2*b2 S T k U
  last : 0 < cubic S T k U x

theorem Positive.strict {S T k U x y : ℝ} (h : Positive S T k U x) (hy : 0 < y) (hx : y ≤ x) :
    0 < cubic S T k U y := by
  apply pos_of_mul_pos_right _ (show 0 ≤ x^3 from pow_nonneg (hy.le.trans hx) _)
  rw [show x^3 * cubic S T k U y =
    b0 S k U*(x-y)^3 + (3*b0 S k U + x*b1 S T k U)*y*(x-y)^2 +
    (3*b0 S k U+2*x*b1 S T k U+x^2*b2 S T k U)*y^2*(x-y) +
    cubic S T k U x*y^3 by unfold cubic b0 b1 b2;ring]
  have := h.one
  have := h.two
  have := h.left
  have := h.last
  have := sub_nonneg.mpr hx
  positivity

theorem cubic_forbidden {S T k U x y W r : ℝ}
    (h : Positive S T k U x) (hy : 0 < y) (hx : y ≤ x) (hx' : x < 1)
    (hk : 0 ≤ k) (hk' : k*x ≤ 1) (hp : 0 < r) (hu : 0 ≤ U)
    (hw : W ≤ (1-y)*(1-k*y)^2) (h0 : S-T*y ≤ r) (h1 : r ≤ W*(r+U*y)) :
    False := by
  have hr : 0 ≤ 1+(1-y)*(2*k-k^2*y) := by
    have hky : k*y ≤ 1 := (mul_le_mul_of_nonneg_left hx hk).trans hk'
    rw [show 2*k-k^2*y=k*(2-k*y) by ring]
    have := sub_nonneg.mpr (hx.trans hx'.le)
    have : 0 ≤ 2-k*y := by linarith
    positivity
  have he := (mul_le_mul_of_nonneg_right h0 hr)
  have hc := h.strict hy hx
  unfold cubic at hc
  have hh := h1.trans (mul_le_mul_of_nonneg_right hw (by positivity))
  linarith only [hh,mul_le_mul_of_nonneg_right he hy.le,mul_pos hc hy]


def Compares (n : ℕ) (t x l r : ℝ) :=
  ∀ z : ℝ, 0 < z → z ≤ 1 → gap n t = z*x →
    z*l ≤ gap (n-1) t → z*r ≤ gap (n+1) t → False

theorem Bounds.compares {A q U D k x l r : ℝ} (hn : 0 < n) (ht : 0 < t)
    (H : Bounds n t A q U D) (hx : x < 1) (hk : 0 ≤ k) (hk' : k*x ≤ 1)
    (hl : 2*k*x ≤ l+r) (h : Positive (1-D) (A-D/2) k U x) :
    Compares n t x l r := by
  intro z hz hz' hy ha hb
  have hp := (gap_range hn ht).1
  have hh : gap n t ≤ x := by
    rw [hy] at hp ⊢
    exact mul_le_of_le_one_left (pos_of_mul_pos_right hp hz.le).le hz'
  apply cubic_forbidden h hp hh hx hk hk' (fraction_pos hn ht) H.positive _
    (Bounds.ordinary hn ht H) (Bounds.joint hn ht H)
  have hg : ratio (n-1) t+ratio (n+1) t ≤ 2*(1-k*gap n t) := by
    rw [hy];unfold gap at ha hb; linarith only [ha,hb,mul_le_mul_of_nonneg_left hl hz.le]
  have h1 := add_pos (ratio_pos (n-1) ht) (ratio_pos (n+1) ht)
  have h2 := pow_le_pow_left₀ h1.le hg 2
  rw [factor,show 1-gap n t = ratio n t by unfold gap;ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (ratio_pos n ht).le
  linarith only [h2,sq_nonneg (ratio (n-1) t-ratio (n+1) t)]
end
end HeatKernel.FirstFoot.Ensemble
