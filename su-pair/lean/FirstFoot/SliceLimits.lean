/-
Both the determinant and the compensated derivative share the same scaling and exponential in the tilt.
-/
import FirstFoot.SliceConstant
import FirstFoot.SharpTangent

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {y : ℝ}

theorem border_limit (d j : ℕ) (s : ℝ) {f : ℕ → ℝ → ℝ} {z : ℕ → ℝ}
    (hz : ∀ k, Tendsto (f k) atTop (𝓝 (z k))) :
    Tendsto (fun t => commonFactor d j t *
      Sharp.border (d+j) (tilt d j s t) (fun k _ => f k t) t)
        atTop (𝓝 (constant d j * ladder (-1) z j d * exp (j*s))) := by
  have h := test_limit (d := d) (j := j) (table_limit s hz)
  rw [leading_det] at h
  apply h.congr
  intro t
  rw [changed_det]
  exact congrArg (fun r => commonFactor d j t * r)
    (adjusted_border (d+j) t (tilt d j s t) (fun k _ => f k t))

theorem along (m k : ℕ) {v : ℝ → ℝ} (hv : Tendsto v atTop (𝓝 1))
    (hy : 0 < y) (hu : y < 1) :
    Tendsto (fun t => Sharp.marked m y (v t) k t) atTop (𝓝 (Sharp.gradient y k)) := by
  have h (i : ℕ) := marked_one m i hv hy hu
  have he := (h (k+1)).sub ((h k).scale y)
  rw [pow_succ',sub_self] at he
  have ha := ((h (k-1)).scale k).sub (he.multiply.scale 2)
  rw [mul_zero,sub_zero] at ha
  apply ha.limit.congr
  intro t
  simp only [Sharp.marked,Sharp.piece,pureColumn,lowering,LinearMap.coe_mk,
    AddHom.coe_mk,act]
  ring

theorem value_limit (d j : ℕ) (s : ℝ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (fun t => commonFactor d j t * Sharp.value (d+j) y (tilt d j s t) t)
      atTop (𝓝 (constant d j * ladder (-1) (fun k => y^k) j d * exp (j*s))) := by
  have h := border_limit d j s (f := fun k t => Sharp.piece (d+j) y (tilt d j s t) 0 k t)
    (z := fun k => y^k) (fun k => (marked_one _ k (tilt_limit d j s) hy hu).limit)
  apply h.congr
  intro t
  rw [Sharp.value,Sharp.piece_eq]
  rfl

theorem tangent_limit (d j : ℕ) (s : ℝ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (fun t => commonFactor d j t * Sharp.tangent (d+j) y (tilt d j s t) t)
      atTop (𝓝 (constant d j * ladder (-1) (Sharp.gradient y) j d * exp (j*s))) := by
  have h := border_limit d j s (f := fun k t => Sharp.marked (d+j) y (tilt d j s t) k t)
    (z := Sharp.gradient y) (fun k => along _ k (tilt_limit d j s) hy hu)
  apply h.congr
  intro t
  rw [Sharp.tangent_eq]
  rfl

end SliceLimit

end
end HeatKernel.FirstFoot
