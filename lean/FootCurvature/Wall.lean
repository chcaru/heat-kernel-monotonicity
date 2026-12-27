/-
Recover the heat density on the open ray with one scalar depending
only on time and degree. Continuity and differentiation identify
the edge values and edge derivative with the same normalization.
-/
import FootCurvature.Rate
import FootCurvature.Sine
import CommonRay.Signs
import CommonRay.Strip

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians

variable {d : ℕ} {t T y r : ℝ}

def lane (d : ℕ) (t y r : ℝ) := density t (onAxis d y r)

def slope (d : ℕ) (t y r : ℝ) := velocity (by omega) (axis d y) t (onAxis d y r)

def bend (d : ℕ) (t y r : ℝ) := bending (by omega) (axis d y) t (onAxis d y r)

def edgeSlope (d : ℕ) (t y : ℝ) := velocity (by omega) (tangentEdge d) t (endpoint d y)

theorem first (d : ℕ) (ht : 0 < t) (y r : ℝ) :
    HasDerivAt (lane d t y) (slope d t y r) r := by
  simpa only [one_mul] using! CommonRay.first (show 0 < d+2 by omega) ht (axis_tangent d y) 1 r

theorem second (d : ℕ) (ht : 0 < t) (y r : ℝ) :
    HasDerivAt (slope d t y) (bend d t y r) r := by
  simpa only [one_mul] using! CommonRay.second (show 0 < d+2 by omega) ht (axis_tangent d y) 1 r

theorem tangent (d : ℕ) (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun u => lane d t u 1) (edgeSlope d t y) y := by
  have h := CommonRay.first (show 0 < d+2 by omega) ht (edge_tangent d) (endpoint d y) 0
  rw [ray_start,mul_one] at h
  have hh := h.comp_of_eq y ((hasDerivAt_id' y).sub_const y) (sub_self y).symm
  rw [mul_one] at hh
  refine hh.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  rw [Function.comp_apply,endpoint_line,add_sub_cancel]
  rfl

theorem at_end (d : ℕ) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    slope d t y 1 = (y-projection d) * edgeSlope d t y := by
  change velocity _ (axis d y) t (endpoint d y) = _
  rw [edgeSlope,axis_velocity d ht,edge_velocity d ht,
    radial_identity d ht _ hy hu,mul_div_assoc]

theorem density_agrees (d : ℕ) (ht : 0 < t) (hT : 0 < π^2/t) :
    ∃ C : ℝ, 0 < C ∧ Agreement d hT (lane d t) C 0 := by
  obtain ⟨c,hc,h⟩ := Lattice.universal_agrees d hT
  refine ⟨c / Turns.scale (d+2) (π^2/t),div_pos hc (Turns.scale_pos (by omega) hT),?_⟩
  intro v r hv hu hr hs
  rw [lane,onAxis,density_eq (by omega) ht]
  change Turns.value _ (ray (generator (Radial.lift d v)) _ r) = _
  rw [value_ray _ (Radial.trace_zero d v) (axis_tangent d v).path,
    h v r hv hu hr hs _ (Radial.represents d hT v r),
    Radial.formula hT hs.ne (Radial.represents d hT v r)]
  ring

variable {C : ℝ}

theorem endpoint_value (ht : 0 < t) (hT : 0 < π^2/t) (h : Agreement d hT (lane d t) C 0)
    (hy : 0 < y) (hu : y < 1) :
    lane d t y 1 = C * Mixed.profile (d+1) (π^2/t) y := by
  have he : lane d t y =ᶠ[𝓝[<] (1:ℝ)] (fun r => C * Radial.onRay d hT y r + 0) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact h _ _ hy hu hr.1 hr.2
  have hh := from_left (first d ht y 1)
    (((Radial.radial_derivative d hT hy hu).const_mul C).add_const 0) he
  simpa only [Radial.onRay_one,add_zero] using hh.1

end
end HeatKernel.FirstFoot.FootCurvature
