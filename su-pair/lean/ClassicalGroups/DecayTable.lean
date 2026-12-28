/-
Rational certification of each update of the half-shift damping rate.
-/
import ClassicalGroups.DecayStep

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open RatPoint

structure Update (c d : ℝ) : Prop where
  start : 0.063 ≤ c
  positive : 0 ≤ d
  test : ∃ r : ℝ, 0.52*13.4 ≤ r*exp (4*c*13.4) ∧
    (9.87*d ≤ 1-r ∨ 9.87*d ≤ 1.51*(1-r)-0.04*13.4^2*r)

theorem advance {c d : ℝ} (hn : 49 ≤ n) (ht : 0 < t) (hb : 13.4 ≤ n*t)
    (h0 : Damp n t c) (h1 : Damp (n-1) t c) (h2 : Damp (n+1) t c)
    (H : Update c d) : Damp n t d := by
  have hp : 0 < n := by omega
  obtain ⟨r,he,hr⟩ := H.test
  have hh := (mul_le_mul_of_nonneg_left (damp_decay hn ht hb h0 h1 h2)
    (sq_nonneg _)).trans (decay_envelope hb H.start he)
  have hu : fraction n t ≤ r := by
    have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hb 2)
      (fraction_pos hp ht).le
    linarith only [hh,hx]
  apply damp_of hp ht H.positive
  rcases hr with h|h
  · linarith only [h,hu,basic_loss hp ht]
  linarith only [h,hu,hh,gain hn ht (by linarith)]

def nextTest (c d r : RatPoint) :=
  let b := fixed 13400000
  let L := fixed 9870000*d
  (fixed 63000).le c && (0:RatPoint).le d && (0:RatPoint).le r &&
  (fixed 520000*b).le (r*low (4*c*b)) &&
  (L.le (1-r) || L.le (fixed 1510000*(1-r)-fixed 40000*b^2*r))

theorem checkUpdate {c d r : RatPoint} (h : nextTest c d r = true) :
    Update c.value d.value := by
  simp only [nextTest,Bool.and_eq_true,Bool.or_eq_true,le_true,value_mul,
    value_pow,value_sub,lit0,lit1] at h
  obtain ⟨⟨⟨⟨hc,hd⟩,hr⟩,he⟩,hu⟩ := h
  have hh := low_le (4*c*fixed 13400000) (by
    rw [value_mul,value_mul,lit4]
    rw [fixed_eq] at hc ⊢;norm_num at hc ⊢;linarith)
  rw [value_mul,value_mul,lit4] at hh
  have hf := he.trans (mul_le_mul_of_nonneg_left hh hr)
  refine ⟨?_,hd,r.value,?_,?_⟩
  · rw [fixed_eq] at hc;norm_num at hc ⊢;exact hc
  · norm_num [fixed_eq] at hf ⊢;exact hf
  norm_num [fixed_eq] at hu ⊢;exact hu


theorem raise0 : Update 0.063 0.077 := by
  have hh := checkUpdate (c := fixed 63000) (d := fixed 77000)
    (r := fixed 239000) (by decide +kernel)
  norm_num [fixed_eq] at hh ⊢
  exact hh

theorem raise1 : Update 0.077 0.089 := by
  have hh := checkUpdate (c := fixed 77000) (d := fixed 89000)
    (r := fixed 114000) (by decide +kernel)
  norm_num [fixed_eq] at hh ⊢
  exact hh

theorem raise2 : Update 0.089 0.099 := by
  have hh := checkUpdate (c := fixed 89000) (d := fixed 99000)
    (r := fixed 60000) (by decide +kernel)
  norm_num [fixed_eq] at hh ⊢
  exact hh

theorem raise3 : Update 0.099 0.120 := by
  have hh := checkUpdate (c := fixed 99000) (d := fixed 120000)
    (r := fixed 35000) (by decide +kernel)
  norm_num [fixed_eq] at hh ⊢
  exact hh

theorem raise4 : Update 0.120 0.142 := by
  have hh := checkUpdate (c := fixed 120000) (d := fixed 142000)
    (r := fixed 11400) (by decide +kernel)
  norm_num [fixed_eq] at hh ⊢
  exact hh
end
end HeatKernel.FirstFoot.Ensemble
