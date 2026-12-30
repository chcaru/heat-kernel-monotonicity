/-
Isometry with the simultaneous antipodal quotient for a projected locked sector.
-/
import PolarHeat.LockedDimensions
import PolarHeat.PairedRadius
import PolarHeat.PairedDisplacement

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

open Deck Module Submodule Real
variable {i j : M.Root F} {Q : Submodule ℤ F}
    (p : Periods (M.roots h) (M.periods h) Q)
    (hk : Lock (M.roots h) (M.periods h) i j)
    (d : IndependentPeriods (M.periods h) (block (M.roots h) i ⊔ block (M.roots h) j))
include p hk d

open Round
set_option maxHeartbeats 550000 in
theorem paired_joint : Joint (q.piece (M.side (block (M.roots h) i ⊔ block (M.roots h) j))) := by
  rw [M.pair_side]
  let A := M.tangentBlock h i
  let B := M.tangentBlock h j
  let E := EuclideanSpace ℝ (Fin (finrank ℝ A + 1))
  let r := ‖M.weight h i‖⁻¹
  have ha : 2 ≤ finrank ℝ A := M.solo_two h hk.left
  have hb : 2 ≤ finrank ℝ B := M.solo_two h hk.right
  have he : finrank ℝ E = finrank ℝ A + 1 := finrank_euclideanSpace_fin
  have ht : finrank ℝ A = finrank ℝ B := M.rank_locked h hk
  obtain ⟨u⟩ := unit_exists (E := E) (by omega)
  obtain ⟨f⟩ := frames_of_rank (E := E) (F := A) he
  obtain ⟨g⟩ := frames_of_rank (E := E) (F := B) (by omega)
  haveI := unit_exists (E := A) (by omega)
  haveI := unit_exists (E := B) (by omega)
  have a : M.Spherical A r := M.spherical_block h hk.left
  have b : M.Spherical B r := by
    unfold r
    rw [M.radius_locked h hk]
    exact M.spherical_block h hk.right
  have ho := M.block_distinct h hk.different
  have s := M.block_summand h i
  refine ⟨E,inferInstance,inferInstance,inferInstance,by omega,r,a.pos,q.paired f g u r,
    q.paired_onto f g u s ho a b ha hb,fun c e => ?_⟩
  obtain ⟨v,hv,w,hw,hv',hw',hf⟩ := q.paired_difference f g u s ho a b ha hb c e
  have hi : ‖axis (M.roots h) i‖ = r * π := M.radius_axis h i
  have hj : ‖axis (M.roots h) j‖ = r * π := by rw [M.radius_axis,← M.radius_locked h hk]
  have hm (x y : UnitVec E) : arc r x y ≤ r * π :=
    mul_le_mul_of_nonneg_left (arccos_le_pi _) a.pos.le
  rw [hf,q.locked_norm h p hk d hv hw (by rw [hv',hi]; exact hm _ _)
    (by rw [hw',hj]; exact hm _ _),hv',hw',hi,hj]
  simp only [Round.cost,Round.anti,arc_opposite]

end Orbit
end SymmetricPair
end
end PolarHeat
