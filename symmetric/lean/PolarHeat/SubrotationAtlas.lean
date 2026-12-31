/-
Smooth changes of rotation subgroup coordinates.
-/
import PolarHeat.SubrotationPatch

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
variable {K : Subgroup (SO ι)}

namespace Subrotation
variable {r : Realizes S K}

scoped instance (priority := 2300) algTopology (S : Submodule ℝ (Mat ι)) :
    TopologicalSpace S :=
  NormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

namespace PatchData
variable (d : PatchData r)

lemma base (x : K) : x ∈ (d.patch x).source := by
  refine ⟨Set.mem_univ _,?_⟩
  change x⁻¹ * x ∈ d.chart.source
  rw [inv_mul_cancel]
  exact d.origin

lemma zero_at (x : K) : d.patch x x = 0 := by
  change d.L (x⁻¹ * x).val.val = 0
  rw [inv_mul_cancel]
  exact d.center

abbrev charts (d : PatchData r) : ChartedSpace S K where
  atlas := Set.range d.patch
  chartAt := d.patch
  mem_chart_source := d.base
  chart_mem_atlas x := ⟨x,rfl⟩

omit d in
lemma ambient (x : K) :
    ContDiff ℝ ∞ (fun v : S => x.val.val * exp v.val) :=
  contDiff_const.mul (MatrixFlow.smooth.comp S.subtypeL.contDiff)

lemma transition (x y : K) (v : S) (hv : x * expo r v ∈ (d.patch y).source) :
    ContDiffAt ℝ ∞ (d.patch y ∘ (d.patch x).symm) v := by
  have hm : y⁻¹ * (x * expo r v) ∈ d.U := hv.2.1
  have ha : ContDiffAt ℝ ∞ (fun w : S => (y⁻¹).val.val * (x.val.val * exp w.val)) v :=
    contDiffAt_const.mul (ambient x).contDiffAt
  change ContDiffAt ℝ ∞ (d.L ∘ (fun w : S => (y⁻¹).val.val * (x.val.val * exp w.val))) v
  exact (d.smooth _ hm).comp v ha

theorem manifold : letI := d.charts
    IsManifold 𝓘(ℝ,S) ∞ K := by
  letI := d.charts
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ v hv
  exact (d.transition x y v hv.1.2).contDiffWithinAt

end PatchData

end Subrotation

end
end PolarHeat.RotationGroup
