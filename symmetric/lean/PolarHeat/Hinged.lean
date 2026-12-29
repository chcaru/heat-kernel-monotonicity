/-
The hinged energy gap and its zero set for the convention ∂ₜu=Δu.
Derivative matching follows from an upper support at each midpoint.
-/
import PolarHeat.ManyCenters
import PolarHeat.Segment
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Bridge
noncomputable section

open MeasureTheory

variable {X : Type*} [MetricSpace X]

def energy (a x : X) := dist a x ^ 2 / 2

def gap (a x b : X) := dist a b ^ 2 + dist b x ^ 2 - energy a x

def midpoints (a x : X) := {b | dist a b = dist a x / 2 ∧ dist b x = dist a x / 2}

lemma gap_nonneg (a x b : X) : 0 ≤ gap a x b := by
  have h := pow_le_pow_left₀ dist_nonneg (dist_triangle a b x) 2
  rw [gap,energy]
  nlinarith [sq_nonneg (dist a b - dist b x)]

lemma gap_zero {a x b : X} : gap a x b = 0 ↔ b ∈ midpoints a x := by
  rw [gap,energy]
  constructor
  · intro e
    have h := pow_le_pow_left₀ dist_nonneg (dist_triangle a b x) 2
    have he : dist a b = dist b x := by nlinarith [sq_nonneg (dist a b - dist b x)]
    rw [he] at e
    have h' : dist b x = dist a x / 2 := by
      rw [← sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg two_pos.le)]
      linarith
    exact ⟨he.trans h',h'⟩
  · intro h
    rw [h.1,h.2]
    ring

lemma gap_pos {a x b : X} (h : b ∉ midpoints a x) : 0 < gap a x b :=
  lt_of_le_of_ne (gap_nonneg ..) (fun e => h (gap_zero.mp e.symm))

lemma segment_mid {γ : ℝ → X} (h : Segment γ) :
    γ (1/2) ∈ midpoints (γ 0) (γ 1) := by
  have hh : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  constructor
  · rw [h 0 (by simp) _ hh]; norm_num; ring
  rw [h _ hh 1 (by simp)]; norm_num; ring

lemma endpoint {a b : X} {c : ℝ → X} {d e : ℝ}
    (hm : b ∈ midpoints a (c 0))
    (hd : HasDerivAt (fun s => energy a (c s)) d 0)
    (he : HasDerivAt (fun s => dist b (c s) ^ 2) e 0) : e = d := by
  have h : HasDerivAt (fun s => gap a (c s) b) (e-d) 0 :=
    (he.const_add (dist a b ^ 2)).sub hd
  have hl : IsLocalMin (fun s => gap a (c s) b) 0 :=
    Eventually.of_forall fun s => (gap_zero.mpr hm).trans_le (gap_nonneg ..)
  exact sub_eq_zero.mp (hl.hasDerivAt_eq_zero h)
end
end PolarHeat.Bridge
