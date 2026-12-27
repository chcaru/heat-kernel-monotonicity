/-
At short times the exponential gap between any two radii absorbs a
prescribed Laplace weight if the smaller radius is sufficiently small.
-/
import CommonRay.Varadhan
import CommonRay.Control

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay MetricHeat

variable {n d : ℕ} {B : Fin d → Mat n} {b c t : ℝ} {x y : SU n}

theorem damp_zoom (ht : 0 < t) (hc : c ≤ 4*b) :
    zoom c t * CommonRay.damp b t ≤ 1 := by
  rw [zoom,CommonRay.damp,← exp_add,exp_le_one_iff]
  field_simp
  linarith

theorem close_early (hn : 0 < n) (h : Axes B) (hc : c ≤ 4*b)
    (hx : c < (h.space.dist 1 x)^2) (hy : (h.space.dist 1 y)^2 < c) :
    ∃ a ∈ Set.Ioc (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) a,
      CommonRay.damp b t ≤ density t y - density t x := by
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((upper_rate hn h 1 x hx).eventually (gt_mem_nhds zero_lt_one)).and
      ((lower_rate hn h 1 y hy).eventually (eventually_gt_atTop 2)))
  refine ⟨min a 1,⟨lt_min ha zero_lt_one,min_le_right _ _⟩,?_⟩
  intro t ht
  obtain ⟨hu,hl⟩ := he ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
  change zoom c t * heat t 1 x < 1 at hu
  change 2 < zoom c t * heat t 1 y at hl
  simp only [heat,inv_one,one_mul] at hu hl
  refine le_of_mul_le_mul_left ((damp_zoom ht.1 hc).trans ?_) (zoom_pos _ _)
  rw [mul_sub]
  linarith

theorem early_gap (hn : 2 ≤ n) (hb : 0 < b) (hx : x ≠ 1) :
    ∀ᶠ y : SU n in 𝓝 1, ∃ a ∈ Set.Ioc (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) a,
      CommonRay.damp b t ≤ density t y - density t x := by
  have hp : 0 < n := by omega
  obtain ⟨B,h⟩ := coordinates_exist hp
  letI := h.space
  letI := h.space.toPseudoMetricSpace
  have hd : 0 < h.space.dist 1 x := dist_pos.mpr (Ne.symm hx)
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min (by positivity : 0 < 4*b) (sq_pos_of_pos hd))
  have hg : Continuous (fun g => (h.space.dist 1 g)^2) :=
    (show Continuous (fun g : SU n => dist (1:SU n) g) from
      continuous_const.dist continuous_id).pow 2
  have h0 : (h.space.dist 1 1)^2 < c := by
    change (dist (1:SU n) 1)^2 < c
    simpa using hc
  filter_upwards [(hg.tendsto 1).eventually (gt_mem_nhds h0)] with y hy
  exact close_early hp h (lt_min_iff.mp hc').1.le (lt_min_iff.mp hc').2 hy

end
end HeatKernel.FirstFoot.SmallRanks
