/-
A long minimizing hinge is bounded above by its short central portion, rescaled by the time fraction.
-/
import PolarHeat.Hinged
import PolarHeat.LocalProjection

open Filter Metric
open scoped Topology
namespace PolarHeat.Bridge
noncomputable section

variable {X : Type} [MetricSpace X] {a x b y : X} {s : ℝ}

theorem shorten (j : Joined X) (a b : X) (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ z : X, dist a z = (1-s) * dist a b ∧ dist z b = s * dist a b := by
  obtain ⟨γ,h,h₀,h₁⟩ := j b a
  have ht : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.le,hs'⟩
  refine ⟨γ s,?_,?_⟩
  · rw [← h₀,← h₁,h 1 (by simp) s ht,dist_comm (γ 1) (γ 0),abs_of_nonneg (sub_nonneg.mpr hs')]
  rw [← h₀,← h₁,h s ht 0 (by simp),dist_comm (γ 1) (γ 0),sub_zero,abs_of_pos hs]

theorem short_support (hs : 0 < s) (hs' : s ≤ 1) {z : X}
    (h : dist a z = (1-s) * dist a b) (y : X) :
    s * dist a y ^ 2 ≤ s*(1-s)*dist a b ^ 2 + dist z y ^ 2 := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
    (dist_triangle a z y) 2) hs.le
  rw [h] at hh
  refine hh.trans ?_
  linarith only [mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg (dist z y - s * dist a b))]

theorem short_gap (j : Joined X) (hm : b ∈ midpoints a x) (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ u v, dist u b = s * (dist a x / 2) ∧ dist v b = s * (dist a x / 2) ∧
      b ∈ midpoints u v ∧ ∀ y, s * gap a x y ≤ gap u v y := by
  obtain ⟨u,hu,hu'⟩ := shorten j a b hs hs'
  obtain ⟨v,hv,hv'⟩ := shorten j x b hs hs'
  have hx : dist x b = dist a x / 2 := (dist_comm x b).trans hm.2
  rw [hm.1] at hu'
  rw [hx] at hv'
  have hd : dist u v = s * dist a x := by
    have h₁ := dist_triangle a u x
    have h₂ := dist_triangle u v x
    have h₃ := dist_triangle u b v
    rw [hu,hm.1] at h₁
    rw [dist_comm v x,hv,hx] at h₂
    rw [hu',dist_comm b v,hv'] at h₃
    linarith
  refine ⟨u,v,hu',hv',⟨by rw [hu',hd];ring,by rw [dist_comm b v,hv',hd];ring⟩,fun y => ?_⟩
  have hh := short_support hs hs' hu y
  have hk := short_support hs hs' hv y
  rw [hm.1] at hh
  rw [hx,dist_comm x y,dist_comm v y] at hk
  rw [gap,gap,energy,energy,hd]
  linarith
end
end PolarHeat.Bridge
