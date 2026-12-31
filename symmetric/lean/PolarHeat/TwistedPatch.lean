/-
Translate the logarithm chart to any orbit point.
-/
import PolarHeat.TwistedPatchData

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
namespace Twist
variable {r : Twist S}

namespace PatchData
variable (d : PatchData r)

def chart : OpenPartialHomeomorph r.Space S where
  toFun x := d.L x.val.val
  invFun := travel r
  source := d.U ∩ (fun x : r.Space => d.L x.val.val) ⁻¹' d.V
  target := d.V ∩ travel r ⁻¹' d.U
  map_source' x h := ⟨h.2,by change travel r (d.L x.val.val) ∈ d.U;rw [d.left x h.1];exact h.1⟩
  map_target' v h := ⟨h.2,by change d.L (exp v.val) ∈ d.V;rw [d.right v h.1];exact h.1⟩
  left_inv' x h := d.left x h.1
  right_inv' v h := d.right v h.1
  continuousOn_toFun := fun x h =>
    ((d.smooth x h.1).continuousAt.comp (f := raw (r := r)) raw_cont.continuousAt).continuousWithinAt
  continuousOn_invFun := (travel_cont r).continuousOn
  open_target := d.openV.inter (d.openU.preimage (travel_cont r))
  open_source := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact inter_mem (d.openU.mem_nhds hx.1)
      (((d.smooth x hx.1).continuousAt.comp (f := raw (r := r))
        raw_cont.continuousAt).preimage_mem_nhds (d.openV.mem_nhds hx.2))

lemma center : d.L 1 = 0 := by
  have h := d.right _ d.zero
  change d.L (exp (0 : Mat ι)) = _ at h
  rwa [NormedSpace.exp_zero] at h

lemma origin : r.origin ∈ d.chart.source := ⟨d.one,show d.L 1 ∈ d.V by rw [d.center];exact d.zero⟩

def patch (x : r.Space) : OpenPartialHomeomorph r.Space S :=
  (r.move (choose x)).symm.toOpenPartialHomeomorph.trans d.chart

lemma apply (x y : r.Space) : d.patch x y = d.L (raw (act (choose x)⁻¹ y)) := rfl

lemma symm (x : r.Space) (v : S) : (d.patch x).symm v = act (choose x) (r.travel v) := rfl

lemma base (x : r.Space) : x ∈ (d.patch x).source := by
  refine ⟨Set.mem_univ _,?_⟩
  change (r.move (choose x)).symm x ∈ d.chart.source
  rw [(r.move (choose x)).symm_apply_eq.mpr (reaches_at x).symm]
  exact d.origin

lemma zero_at (x : r.Space) : d.patch x x = 0 := by
  change d.L (raw ((r.move (choose x)).symm x)) = _
  rw [(r.move (choose x)).symm_apply_eq.mpr (reaches_at x).symm]
  exact d.center

end PatchData

end Twist

end
end PolarHeat.RotationGroup
