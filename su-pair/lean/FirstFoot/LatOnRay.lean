/-
The universal wrapped value on the open part of a radial segment.
-/
import FirstFoot.LatShape

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

open Radial

variable {d : ℕ} {t s y : ℝ}

theorem shape (d : ℕ) (hy : 0 < y) (hu : y < 1) (hs : 0 < s) (hv : s < 1) :
    orders (s • lift d y) = pattern d ∧
    normal (s • lift d y) = constant d * delta (s • lift d y) := by
  let a := s*(y-center d y)
  let b := s*(1-center d y)
  let c := s*(-center d y)
  have e : s • lift d y = two d a b c := by
    funext i
    cases i using Fin.cases
    · simp [two,lift,a]
    next i =>
      cases i using Fin.cases <;> simp [two,lift,b,c]
  rw [e]
  have h0 : 0 < s*y := mul_pos hs hy
  have h1 : s*y < s := mul_lt_of_lt_one_right hs hu
  apply pattern_two d
  · rw [show a-b = s*y-s by unfold a b; ring]
    exact negative_wall (by linarith only [h0,hv]) (sub_neg.mpr h1)
  · rw [show a-c = s*y by unfold a c; ring]
    exact unit_wall h0 (h1.trans hv)
  · rw [show b-c = s by unfold b c; ring]
    exact unit_wall hs hv

theorem on_ray (d : ℕ) (t : ℝ) (hy : 0 < y) (hu : y < 1) (hs : 0 < s) (hv : s < 1) :
    wrap t (s • lift d y) = (constant (d+1))⁻¹ * Lattice.kernel d t (s • lift d y) := by
  obtain ⟨ho,hn⟩ := shape d hy hu hs hv
  rw [wrap,ho,hn,Lattice.kernel,constant]
  have hp := constant_pos d
  have hq := regular (d := d) hy hu hs hv
  field_simp

theorem universal_agrees (d : ℕ) (ht : 0 < t) : Agrees d t (wrap t) := by
  refine ⟨_,inv_pos.mpr (constant_pos (d+1)),fun y s hy hu hs hv a ha => ?_⟩
  rw [on_ray d t hy hu hs hv,value ht ha]

end Lattice

end
end HeatKernel.FirstFoot
