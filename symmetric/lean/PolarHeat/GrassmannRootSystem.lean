/-
The labels are nonredundant up to sign, and give precisely the B₃ rows.
-/
import PolarHeat.GrassmannRootLabels

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

theorem simple (hs : 0 < s) : Simple (factors s) := by
  constructor
  · rintro (p|p) <;> simp [factors,hs]
  intro l k he
  change root s l = root s k ∨ root s l = -root s k at he
  apply (RotationGroup.simple 2 1).distinct
  change RotationGroup.vector l = RotationGroup.vector k ∨
    RotationGroup.vector l = -RotationGroup.vector k
  rcases he with he|he
  · left
    apply (steps_chart 2).ext
    intro i
    rw [ClassicalType.entry,ClassicalType.entry,rescale,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm _ (steps 2 i),real_inner_comm (RotationGroup.vector k) (steps 2 i),
      ← pair_root s,← pair_root s,he]
  right
  apply (steps_chart 2).ext
  intro i
  rw [ClassicalType.entry,ClassicalType.entry,rescale,real_inner_smul_left,real_inner_smul_left,
    inner_neg_right,real_inner_comm _ (steps 2 i),real_inner_comm (RotationGroup.vector k) (steps 2 i),
    ← pair_root s,← pair_root s,he,inner_neg_left]

theorem rows (s : ℕ) :
    Rows (factors s) (rescale size ∘ axis s) (s:ℝ) 0 1 := by
  intro g hg
  have hm (i j : Fin 3) : PDE.pair g (short s i) (short s j) =
      PDE.pair g (short s j) (short s i) := by
    rw [PDE.pair,PDE.pair,← neg_sub (short s j),hg,add_comm (short s i)]
  change _ = _ * (∑ i, g (short s i)) + _ + 1/2 *
    ∑ i, ∑ j, if i = j then 0 else PDE.pair g (short s i) (short s j)
  rw [mass,Fintype.sum_sum_type,zero_mul,add_zero,← count_edges _ hm,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp [factors,root,long,PDE.pair,sub_eq_add_neg,Finset.mul_sum]
  ring_nf
  exact sum_congr rfl fun _ _ => add_comm _ _

end Flat

end
end PolarHeat.ThreePlane
