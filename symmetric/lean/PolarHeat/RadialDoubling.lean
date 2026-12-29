/-
Infinitesimal doubling bound even when the doubled endpoint is conjugate.
-/
import PolarHeat.RadialMetric

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
open JacobiFrame

namespace RadialMetric
variable (D : RadialMetric R T)

private lemma errors {c ε δ X Y q r u : ℝ} (_hc : 0 < c) (hu : 0 ≤ u) (he : 0 < ε)
    (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hd : δ ≤ c/2) (he' : δ ≤ c*ε/4)
    (h : c*u ≤ q) (h' : r ≤ 4*q)
    (h₁ : |X^2 - q| ≤ δ*u) (h₂ : |Y^2 - r| ≤ δ*(4*u)) : Y ≤ (2+ε)*X := by
  have hl := (abs_le.mp h₁).1
  have hj := (abs_le.mp h₂).2
  have hw : c*u ≤ 2*X^2 := by linarith [mul_le_mul_of_nonneg_right hd hu]
  apply (sq_le_sq₀ hy (by positivity : 0 ≤ (2+ε)*X)).mp
  nlinarith only [hl,hj,h',mul_le_mul_of_nonneg_right he' hu,
    mul_le_mul_of_nonneg_left hw he.le,sq_nonneg (ε*X)]

include D in
theorem estimate (hx : Regular R x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b in 𝓝 (T.chart x),
      dist (T.S.flip b T.pole) (T.S.flip (T.chart x) T.pole) ≤ (2+ε)*dist b (T.chart x) := by
  obtain ⟨c,hc,hl⟩ := D.J.lower hx
  let δ := min (c/2) (c*ε/4)
  have hd : 0 < δ := by unfold δ;positivity
  have h : ∀ᶠ v in 𝓝 (0:D.J.E),
      dist (T.S.flip (D.endpoint (D.J.axis x+v)) T.pole) (T.S.flip (T.chart x) T.pole) ≤
        (2+ε)*dist (D.endpoint (D.J.axis x+v)) (T.chart x) := by
    have hdup : Tendsto (fun v : D.J.E => v+v) (𝓝 0) (𝓝 0) := by
      simpa using! ((continuous_id.add continuous_id).tendsto (0:D.J.E))
    filter_upwards [D.jacobi x δ hd,hdup.eventually (D.jacobi (x+x) δ hd)] with v h₁ h₂
    rw [D.double,double_flat,add_add_add_comm,← map_add]
    refine errors hc (sq_nonneg _) he dist_nonneg dist_nonneg
      (min_le_left _ _) (min_le_right _ _) (hl v) (D.J.double x v) h₁ ?_
    have hn : ‖v+v‖^2 = 4*‖v‖^2 := by
      rw [← two_smul ℝ,norm_smul,Real.norm_of_nonneg two_pos.le];ring
    exact hn ▸ h₂
  let A := {b | dist (T.S.flip b T.pole) (T.S.flip (T.chart x) T.pole) ≤
    (2+ε)*dist b (T.chart x)}
  have hU : D.endpoint ⁻¹' A ∈ 𝓝 (D.J.axis x) := by
    have hb : Tendsto (fun w => w - D.J.axis x) (𝓝 (D.J.axis x)) (𝓝 0) := by
      simpa using! ((continuous_id.sub (continuous_const (y := D.J.axis x))).tendsto (D.J.axis x))
    filter_upwards [hb.eventually h] with w hw
    simpa only [add_sub_cancel] using! hw
  exact mem_of_superset (D.openAt x hx _ hU) (Set.image_preimage_subset _ _)

end RadialMetric
end
end PolarHeat
