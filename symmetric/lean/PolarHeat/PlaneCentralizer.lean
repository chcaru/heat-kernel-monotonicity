/-
Entry tests for the centralizer of one plane rotation.
-/
import PolarHeat.PlaneGenerator

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem equal_diagonal {B : Matrix ι ι ℝ} {i j : ι} (h : Commute B (turn i j))
    (g : i ≠ j) : B j j = B i i := by
  have he := congrArg (fun A : Matrix ι ι ℝ => A j i) h.eq
  change (B * turn i j) j i = (turn i j * B) j i at he
  rwa [turn,mul_sub,sub_mul,Matrix.sub_apply,Matrix.sub_apply,mul_single_apply_same,
    mul_single_apply_of_ne _ _ _ _ _ g,single_mul_apply_same,
    single_mul_apply_of_ne _ _ _ _ _ g.symm,mul_one,one_mul,sub_zero,sub_zero] at he

theorem zero_off_plane {B : Matrix ι ι ℝ} {i j k : ι} (h : Commute B (turn i j))
    (g : i ≠ j) (u : k ≠ i) (v : k ≠ j) : B k j = 0 := by
  have he := congrArg (fun A : Matrix ι ι ℝ => A k i) h.eq
  change (B * turn i j) k i = (turn i j * B) k i at he
  rwa [turn,mul_sub,sub_mul,Matrix.sub_apply,Matrix.sub_apply,mul_single_apply_same,
    mul_single_apply_of_ne _ _ _ _ _ g,single_mul_apply_of_ne _ _ _ _ _ v,
    single_mul_apply_of_ne _ _ _ _ _ u,mul_one,sub_zero,sub_zero] at he

end ThreePlane
end
end PolarHeat
