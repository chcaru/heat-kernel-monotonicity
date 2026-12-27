/-
For every positive time cutoff a triangular strip works simultaneously
for all later times. Both the guaranteed width and the normalized
slope are proportional to the displacement on the edge.
-/
import CommonRay.Wedge
import CommonRay.FarCurvature

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {ν : Measure ℝ} {ι : Type} {F : ι → SU (d+2) → ℝ} {w : ι → ℝ}
variable {a : ℝ}

theorem endpoint_rate (hd : 2 ≤ d) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ y in 𝓝[<] (projection d),
      ∀ t, a ≤ t → A*(projection d-y) * fast (d+2) t ≤
        velocity (by omega) (axis d y) t (endpoint d y) := by
  have hc : Continuous (fun z : Time × ℝ => -edge d a z.1 z.2) := (edge_cont d ha).neg
  obtain ⟨c,hc',hs⟩ := uniform_lower (x := projection d) hc (fun q => neg_pos.mpr
    (strict_edge hd ha q))
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have hn : 0 < d+2 := by omega
  refine ⟨_,div_pos hc' (factor_pos (d+2) a 0),?_⟩
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT hp] with y hy hh
  intro t ht
  have h₁ := first hn (ha.trans_le ht) (axis_tangent d y) 1 1
  simp only [one_mul] at h₁
  have h₂ := ((radial_deriv d ha (index ht) y 1).div_const
    (factor (d+2) a t)).add_const (Weyl.kernel t (0:Vec (d+2))).re
  have hv := h₁.unique (h₂.congr_of_eventuallyEq
    (Eventually.of_forall (density_ray d ha ht y (axis_tangent d y).path)))
  have hu : factor (d+2) a t * fast (d+2) t = factor (d+2) a 0 := by
    rw [factor,factor,fast,mul_right_comm,← exp_add]
    ring_nf
  rw [endpoint,hv,radial_identity d ha _ hh.1 (hh.2.trans (by linarith)),
    show c / factor (d+2) a 0 * (projection d-y) * fast (d+2) t =
      (projection d-y) * c / factor (d+2) a t by
      rw [← hu]
      have hf := factor_pos (d+2) a t
      have hf' : 0 < fast (d+2) t := exp_pos _
      field_simp]
  refine div_le_div_of_nonneg_right ?_ (factor_pos _ _ _).le
  exact (mul_le_mul_of_nonneg_left (hy (index ht)).le (sub_nonneg.mpr hh.2.le)).trans_eq (by ring)

theorem time_terminal (hd : 2 ≤ d) (ha : 0 < a) :
    Terminal d (fun t : Set.Ici a => density t.val) (fun t => fast (d+2) t.val) := by
  obtain ⟨A,hA,h₁⟩ := endpoint_rate hd ha
  obtain ⟨M,hM,h₂⟩ := axis_far d ha
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  have hl : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
  refine triangular hd (fun i => exp_pos _) hl hA hM ?_
  filter_upwards [h₁,Ioo_mem_nhdsLT hp] with y hy hh
  intro t r hr
  have ht := ha.trans_le (t.property : a ≤ t.val)
  have hh' : y ∈ Set.Icc (0:ℝ) 1 := ⟨hh.1.le,hh.2.le.trans (by linarith)⟩
  have hv := loss ht d y hr.2
    (M := M * fast (d+2) t.val) (fun _ _ => h₂ t.val t.property y hh' _)
  have hu := (first (show 0 < d+2 by omega) ht (axis_tangent d y) 1 r).deriv
  simp only [one_mul] at hu
  unfold onAxis at *
  rw [hu]
  dsimp only at hv
  linarith [hy t t.property]

end
end HeatKernel.FirstFoot.CommonRay
