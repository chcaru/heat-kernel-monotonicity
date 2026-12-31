/-
Local recovery in the subgroup from the ambient matrix.
-/
import PolarHeat.SubrotationSpeeds
import PolarHeat.RotationImmersion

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
namespace PatchData
variable (d : PatchData r)

theorem local_inverse (x : K) :
    letI := d.atlas
    ∃ g : Mat ι → K, ContMDiffAt 𝓘(ℝ,Mat ι) 𝓘(ℝ,S) ∞ g x.val.val ∧
      ∀ᶠ y in 𝓝 x, g y.val.val = y := by
  letI := d.atlas
  haveI := d.regular
  let F := fun A : Mat ι => d.L ((x⁻¹).val.val * A)
  have ho : x⁻¹*x ∈ d.U := (d.base x).2.1
  have hu : ContDiffAt ℝ ∞ F x.val.val := by
    have h : ContDiffAt ℝ ∞ d.L ((x⁻¹).val.val * x.val.val) := d.smooth _ ho
    exact h.comp _ (contDiffAt_const.mul contDiffAt_id)
  let e := chartAt S x
  have hx : F x.val.val ∈ e.target := (d.patch x).map_source (d.base x)
  have he : ContMDiffAt 𝓘(ℝ,S) 𝓘(ℝ,S) ∞ e.symm (F x.val.val) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hx)
  refine ⟨e.symm ∘ F,he.comp _ (contMDiffAt_iff_contDiffAt.mpr hu),?_⟩
  filter_upwards [(d.patch x).open_source.mem_nhds (d.base x)] with y hy
  exact (d.patch x).left_inv hy

end PatchData

end Subrotation

end
end PolarHeat.RotationGroup
