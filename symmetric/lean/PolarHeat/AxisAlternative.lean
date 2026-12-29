/-
A quantitative alternative for the reflection of the pole.
-/
import PolarHeat.AxisApproximation
import PolarHeat.TransverseLoss
import PolarHeat.JacobiPeriods

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
open JacobiFrame
variable {v : V}

namespace RadialMetric
variable (D : RadialMetric R T)

/-- A nearby center is either close to the flat relative to its distance
to the given axis, or reflection of the pole loses a definite fraction
of the maximum displacement. -/
theorem axis_alternative (hf : Free R v) (hv : D.Stable v)
    {ε : ℝ} (he : 0 < ε) (U : Set V) (hU : U ∈ 𝓝 v) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ y in 𝓝 (T.chart v),
      (∃ u ∈ U, dist y (T.chart u) ≤ ε * dist y (T.chart v)) ∨
      dist (T.S.flip y T.pole) (T.S.flip (T.chart v) T.pole) ≤
        2 * θ * dist y (T.chart v) := by
  obtain ⟨r,hr,hru⟩ := Metric.mem_nhds_iff.mp hU
  have hreg := regular_of_free hf
  obtain ⟨d,hd,hl⟩ := D.J.lower hreg
  obtain ⟨c,hc,ht⟩ := D.J.transverse hf
  let g := min (1/2:ℝ) (c * ε^2 / 16)
  have hg : 0 < g := by unfold g; positivity
  have hg' : g ≤ 1/2 := min_le_left _ _
  refine ⟨1-g,by linarith,by linarith,?_⟩
  let δ := d*g/8
  have hδ : 0 < δ := by unfold δ; positivity
  have h2 : Tendsto (fun w : D.J.E => w+w) (𝓝 0) (𝓝 0) := by
    simpa only [Pi.add_apply,Pi.sub_apply,id_eq,add_zero,sub_self] using! (continuous_id.add continuous_id : Continuous (fun w : D.J.E => w+w)).tendsto 0
  have hw := (D.axis_approx hv).and (Filter.Eventually.and (Filter.eventually_mem_set.mpr (Metric.ball_mem_nhds (0:D.J.E) hr)) ((D.jacobi v δ hδ).and
    (h2.eventually (D.jacobi (v+v) δ hδ))))
  have h' : Tendsto (fun z : D.J.E => z - D.J.axis v) (𝓝 (D.J.axis v)) (𝓝 0) := by
    simpa only [Pi.add_apply,Pi.sub_apply,id_eq,add_zero,sub_self] using! (continuous_id.sub continuous_const :
      Continuous (fun z : D.J.E => z - D.J.axis v)).tendsto (D.J.axis v)
  filter_upwards [D.openAt v hreg _ (h'.eventually hw)] with y hy
  obtain ⟨z,⟨⟨u,hu,ha⟩,hz,h1,h2'⟩,rfl⟩ := hy
  rw [add_sub_cancel] at ha h1
  rw [mem_ball,dist_zero_right] at hz
  by_cases hap : 2 * ‖(z - D.J.axis v) - D.J.axis.toLinearMap.range.starProjection (z - D.J.axis v)‖ ≤
      ε * dist (D.endpoint z) (T.chart v)
  · exact Or.inl ⟨u,hru (by rw [mem_ball,dist_eq_norm]; exact hu.trans_lt hz),ha.trans hap⟩
  right
  rw [D.double,RadialMetric.double_flat]
  rw [show D.J.axis (v+v) + (z - D.J.axis v + (z - D.J.axis v)) = z + z by
    rw [map_add]; abel,← two_smul ℝ (z - D.J.axis v),JacobiFrame.quadratic,norm_smul,Real.norm_of_nonneg two_pos.le,
    mul_pow,show (2:ℝ)^2 = 4 by norm_num,show δ*(4*‖z-D.J.axis v‖^2) =
      4*(δ*‖z-D.J.axis v‖^2) by ring] at h2'
  exact contract_numbers hg hg' (min_le_right _ _) hd hc dist_nonneg (sq_nonneg _)
    (hl _) (ht _) h1 h2' (lt_of_not_ge hap) he

end RadialMetric
end
end PolarHeat
