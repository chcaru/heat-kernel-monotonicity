/-
An open logarithm chart on rotations. Left translation gives a normalized chart at every point.
-/
import PolarHeat.RotationPatchData

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

namespace PatchData
variable (d : PatchData ι)

def chart : OpenPartialHomeomorph (SO ι) (Alg ι) where
  toFun x := d.L x.val
  invFun := expo
  source := d.U ∩ (fun x : SO ι => d.L x.val) ⁻¹' d.V
  target := d.V ∩ expo ⁻¹' d.U
  map_source' x h := ⟨h.2,by change expo (d.L x.val) ∈ d.U;rw [d.left x h.1];exact h.1⟩
  map_target' v h := ⟨h.2,by change d.L (exp v.val) ∈ d.V;rw [d.right v h.1];exact h.1⟩
  left_inv' x h := d.left x h.1
  right_inv' v h := d.right v h.1
  continuousOn_toFun := fun x h =>
    ((d.smooth x h.1).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := expo_cont.continuousOn
  open_target := d.openV.inter (d.openU.preimage expo_cont)
  open_source := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact inter_mem (d.openU.mem_nhds hx.1)
      (((d.smooth x hx.1).continuousAt.comp
        continuous_subtype_val.continuousAt).preimage_mem_nhds (d.openV.mem_nhds hx.2))

lemma center : d.L 1 = 0 := by
  have h := d.right _ d.zero
  change d.L (exp (0 : Mat ι)) = _ at h
  rwa [NormedSpace.exp_zero] at h

lemma origin : 1 ∈ d.chart.source := ⟨d.one,show d.L 1 ∈ d.V by rw [d.center];exact d.zero⟩

def patch (x : SO ι) : OpenPartialHomeomorph (SO ι) (Alg ι) :=
  (Homeomorph.mulLeft x).symm.toOpenPartialHomeomorph.trans d.chart

lemma apply (x y : SO ι) : d.patch x y = d.L ((x⁻¹).val * y.val) := rfl

lemma symm (x : SO ι) (v : Alg ι) : (d.patch x).symm v = x * expo v := rfl

end PatchData

end
end PolarHeat.RotationGroup
