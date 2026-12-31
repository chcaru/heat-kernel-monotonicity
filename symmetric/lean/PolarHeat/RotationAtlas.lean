/-
The usual Lie group atlas defined by the local logarithm and left translations.
-/
import PolarHeat.RotationPatch

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

scoped instance (priority := 2300) algTopology {ι : Type} [Fintype ι] [DecidableEq ι] :
    TopologicalSpace (Alg ι) :=
  NormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

namespace PatchData
variable (d : PatchData ι)

lemma base (x : SO ι) : x ∈ (d.patch x).source := by
  refine ⟨Set.mem_univ _,?_⟩
  change x⁻¹ * x ∈ d.chart.source
  rw [inv_mul_cancel]
  exact d.origin

lemma zero_at (x : SO ι) : d.patch x x = 0 := by
  change d.L (x⁻¹ * x).val = 0
  rw [inv_mul_cancel]
  exact d.center

abbrev charts (d : PatchData ι) : ChartedSpace (Alg ι) (SO ι) where
  atlas := Set.range d.patch
  chartAt := d.patch
  mem_chart_source := d.base
  chart_mem_atlas x := ⟨x,rfl⟩

omit d in
lemma ambient (x : SO ι) :
    ContDiff ℝ ∞ (fun v : Alg ι => x.val * exp v.val) :=
  contDiff_const.mul (MatrixFlow.smooth.comp (skew ι).subtypeL.contDiff)

lemma transition (x y : SO ι) (v : Alg ι) (hv : x * expo v ∈ (d.patch y).source) :
    ContDiffAt ℝ ∞ (d.patch y ∘ (d.patch x).symm) v := by
  have hm : y⁻¹ * (x * expo v) ∈ d.U := hv.2.1
  have ha : ContDiffAt ℝ ∞ (fun w : Alg ι => (y⁻¹).val * (x.val * exp w.val)) v :=
    contDiffAt_const.mul (ambient x).contDiffAt
  change ContDiffAt ℝ ∞ (d.L ∘ (fun w : Alg ι => (y⁻¹).val * (x.val * exp w.val))) v
  exact (d.smooth _ hm).comp v ha

theorem manifold : letI := d.charts
    IsManifold 𝓘(ℝ,Alg ι) ∞ (SO ι) := by
  letI := d.charts
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ v hv
  exact (d.transition x y v hv.1.2).contDiffWithinAt

end PatchData

end
end PolarHeat.RotationGroup
