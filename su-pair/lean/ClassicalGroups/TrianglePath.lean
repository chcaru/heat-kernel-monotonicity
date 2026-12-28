/-
The critical locus stays fixed on the entire trace-to-heat path.
-/
import ClassicalGroups.TraceRay

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)
open HeatKernel.ClassicalGroups.Matching

variable {t x y s : ℝ} {P Q : SU 3} {X Y Z : Mat 3}
open scoped MatrixHeat


theorem path_critical (ht : 0 < t) (hs : s ∈ Scene.segment) (P : SU 3) :
    grad1 (W t s) P.val = 0 ↔ stationary t P := by
  constructor
  · intro h
    obtain ⟨x,y,hc,hor⟩ := represent P
    have hz := grad1_transfer ht hor h
    have hv : vertex x |y| := by
      by_contra hv
      have hn := blend_negative ht hs hc hv
      rw [hz] at hn
      exact lt_irrefl 0 hn
    rw [critical ht]
    rcases hv with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · rw [abs_eq_zero.mp h,pole] at hor
      exact .inl (hor.scalar (z := 1) (by rw [one_smul]; rfl))
    · rw [abs_eq_zero.mp h] at hor
      exact .inr (.inr hor)
    · exact .inr (.inl (far_orbit hor h))
  intro hc
  ext X
  rw [grad1_mix ht,trace_fixed ht hc,grad1_zero ht hc]
  simp

theorem re_pole : realTrace (1 : SU 3).val = 3 := by
  rw [← pole,re_triple]
  norm_num [trace]

theorem re_middle (h : orbit P P0) : realTrace P.val = -1 := by
  rw [h.realTrace_eq,P0,re_triple]
  norm_num [trace]

theorem re_min (hp : minimumSet P) : realTrace P.val = -(3/2) := by
  have h : trace π (π/3) = -(3/2) := by
    unfold trace
    rw [cos_two_mul,cos_pi_div_three,cos_pi]
    ring
  rcases hp with rfl|rfl
  · rw [← other_point,re_triple]
    simpa [trace,cos_neg,mul_neg] using h
  rwa [← far_point,re_triple]
end
end HeatKernel.FirstFoot.Triangle
