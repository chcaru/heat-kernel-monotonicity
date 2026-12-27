/-
The rays avoid the pole at every positive fraction of the segment.
After the explicit speed change each is an isometric interval for
the trace metric, at every pole.
-/
import CommonRay.Series

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {ν : Measure ℝ} {ι : Type} {F : ι → SU (d+2) → ℝ} {w : ι → ℝ}
variable {e : ℕ} {B : Fin e → Mat (d+2)} {y r : ℝ}

theorem onAxis_ne (d : ℕ) (hy : y ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    onAxis d y r ≠ 1 := by
  intro hh
  have he : point (r • Radial.lift d y) = 1 :=
    (onAxis_val d y r).symm.trans (congrArg Subtype.val hh)
  have hl := least_log (Radial.minimal_path d hy.1.le hy.2.le hr.1.le hr.2)
    (0:Mat (d+2)) (by simp) (by simp) (by rw [he,NormedSpace.exp_zero])
  rw [show cost (0:Mat (d+2)) = 0 by simp [cost],cost_smul] at hl
  exact (mul_pos (pow_pos hr.1 2) (lift_cost d hy.2)).not_ge hl

def reach (d : ℕ) (y : ℝ) := √(cost (axis d y))

theorem axis_segment (h : Axes B) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    0 < reach d y ∧ ∀ a : SU (d+2),
      let γ := fun r => a * onAxis d y (r/reach d y)
      γ 0 = a ∧ h.Segment γ (reach d y) ∧
      (∀ r s, 0 ≤ r → r ≤ s → s ≤ reach d y → h.space.dist (γ r) (γ s) = s-r) := by
  have hX := axis_tangent d y
  have hm : Minimizing (axis d y) :=
    minimizing (minimal_edge d hy).1 (lift_width hy.1 hy.2)
  have hp : 0 < cost (axis d y) := lift_cost d hy.2
  exact ⟨sqrt_pos_of_pos hp,fun a => ⟨arc_start a hX.path,
    ⟨h.smoothArc a hX.path,h.isometry a hX.path hX hm hp⟩,
    fun _ _ => h.distance a hX.path hX hm hp⟩⟩

theorem rational_segment (hd : 2 ≤ d) (h : Axes B) :
    ∀ᶠ k in atTop,
      let y := projection d - spacing k
      y ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < reach d y ∧
      (∀ r, (onAxis d y r).val = point (r • Radial.lift d y)) ∧ ∀ a : SU (d+2),
      let γ := fun r => a * onAxis d y (r/reach d y)
      γ 0 = a ∧ h.Segment γ (reach d y) ∧
      (∀ r s, 0 ≤ r → r ≤ s → s ≤ reach d y → h.space.dist (γ r) (γ s) = s-r) := by
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  filter_upwards [(approaching d spacing_pos spacing_limit).eventually
    (Ioo_mem_nhdsLT hp)] with k hk
  have hy : projection d-spacing k ∈ Set.Ioo (0:ℝ) 1 := ⟨hk.1,hk.2.trans (by linarith)⟩
  obtain ⟨hR,hγ⟩ := axis_segment h hy
  exact ⟨hy,hR,onAxis_val d _,hγ⟩

end
end HeatKernel.FirstFoot.CommonRay
