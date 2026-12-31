/-
Open logarithm charts obtained by translation.
-/
import PolarHeat.SubrotationLog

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

scoped instance subgroup_topological (K : Subgroup (SO ι)) : IsTopologicalGroup K := by
  haveI : IsTopologicalGroup (SO ι) := rotations_topological
  infer_instance

namespace PatchData
variable (d : PatchData r)

def chart : OpenPartialHomeomorph K S where
  toFun x := d.L x.val.val
  invFun := expo r
  source := d.U ∩ (fun x : K => d.L x.val.val) ⁻¹' d.V
  target := d.V ∩ expo r ⁻¹' d.U
  map_source' x h := ⟨h.2,by change expo r (d.L x.val.val) ∈ d.U;rw [d.left x h.1];exact h.1⟩
  map_target' v h := ⟨h.2,by change d.L (exp v.val) ∈ d.V;rw [d.right v h.1];exact h.1⟩
  left_inv' x h := d.left x h.1
  right_inv' v h := d.right v h.1
  continuousOn_toFun := fun x h =>
    ((d.smooth x h.1).continuousAt.comp (f := raw (K := K)) raw_cont.continuousAt).continuousWithinAt
  continuousOn_invFun := (expo_cont r).continuousOn
  open_target := d.openV.inter (d.openU.preimage (expo_cont r))
  open_source := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact inter_mem (d.openU.mem_nhds hx.1)
      (((d.smooth x hx.1).continuousAt.comp (f := raw (K := K))
        raw_cont.continuousAt).preimage_mem_nhds (d.openV.mem_nhds hx.2))

lemma center : d.L 1 = 0 := by
  have h := d.right _ d.zero
  change d.L (exp (0 : Mat ι)) = _ at h
  rwa [NormedSpace.exp_zero] at h

lemma origin : 1 ∈ d.chart.source := ⟨d.one,show d.L 1 ∈ d.V by rw [d.center];exact d.zero⟩

def patch (x : K) : OpenPartialHomeomorph K S :=
  (Homeomorph.mulLeft x).symm.toOpenPartialHomeomorph.trans d.chart

lemma apply (x y : K) : d.patch x y = d.L ((x⁻¹).val.val * y.val.val) := rfl

lemma symm (x : K) (v : S) : (d.patch x).symm v = x * expo r v := rfl

end PatchData

end Subrotation

end
end PolarHeat.RotationGroup
