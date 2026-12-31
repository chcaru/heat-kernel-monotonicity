/-
Smooth local left inverses of the matrix embedding at every rotation.
-/
import PolarHeat.RotationSpeeds

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

scoped instance (priority := 2300) matTopology {ι : Type} [Fintype ι] [DecidableEq ι] :
    TopologicalSpace (Mat ι) :=
  NormedAddCommGroup.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

namespace PatchData
variable (d : PatchData ι)

theorem local_inverse (x : SO ι) :
    letI := d.atlas
    ∃ g : Mat ι → SO ι, ContMDiffAt 𝓘(ℝ,Mat ι) 𝓘(ℝ,Alg ι) ∞ g x.val ∧
      ∀ᶠ y in 𝓝 x, g y.val = y := by
  letI := d.atlas
  haveI := d.regular
  let F := fun A : Mat ι => d.L ((x⁻¹).val * A)
  have ho : x⁻¹*x ∈ d.U := (d.base x).2.1
  have hu : ContDiffAt ℝ ∞ F x.val := by
    have h : ContDiffAt ℝ ∞ d.L ((x⁻¹).val * x.val) := d.smooth _ ho
    exact h.comp _ (contDiffAt_const.mul contDiffAt_id)
  let e := chartAt (Alg ι) x
  have hx : F x.val ∈ e.target := (d.patch x).map_source (d.base x)
  have he : ContMDiffAt 𝓘(ℝ,Alg ι) 𝓘(ℝ,Alg ι) ∞ e.symm (F x.val) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hx)
  refine ⟨e.symm ∘ F,he.comp _ (contMDiffAt_iff_contDiffAt.mpr hu),?_⟩
  filter_upwards [(d.patch x).open_source.mem_nhds (d.base x)] with y hy
  exact (d.patch x).left_inv hy

end PatchData

end
end PolarHeat.RotationGroup
