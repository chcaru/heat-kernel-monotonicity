/-
Orthogonal spectral resolution inside a single part of the flat.
-/
import PolarHeat.FlatPartition

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

theorem side_perp (hv : v ∈ M.side S) (hi : M.weight h i ∈ Sᗮ) :
    v ∈ (M.joint i.1)ᗮ := by
  intro z hz
  have hk := M.jac_adjoint (M.normal h i) (M.normal h i) z v
  have hc := M.jac_kernel.mpr (hv (M.normal h i) (Sᗮ.smul_mem _ hi)).2
  rw [M.root_eq h i hz,M.normal_inner,mul_one,one_smul,hc,inner_zero_right] at hk
  exact hk

include h in
theorem side_project (hv : v ∈ M.side S) :
    F.orthogonalProjectionOnto v ∈ S := by
  rw [← M.side_axis h]
  intro y hy
  refine ⟨?_,h.abelian _ y.2 _ (F.orthogonalProjectionOnto v).2⟩
  change ⟪(y:T),F.starProjection v⟫ = 0
  rw [← F.inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr y.2,(hv y hy).1]

theorem side_induction (p : M.Partition h S) {P : T → Prop}
    (flat : ∀ v : F, v ∈ S → P v)
    (root : ∀ j : M.Root F, M.weight h j ∈ S → ∀ v ∈ M.joint j.1, P v)
    (add : ∀ x y, P x → P y → P (x+y)) (hv : v ∈ M.side S) : P v := by
  letI := @Fintype.ofFinite (M.Root F) (M.root_finite h)
  rw [M.projections h v]
  apply add
  · exact flat _ (M.side_project h hv)
  have hz : P 0 := flat 0 S.zero_mem
  have hs (j : M.Root F) : P ((M.joint j.1).starProjection v) := by
    rcases p j with hj|hj
    · exact root j hj _ (starProjection_apply_mem _ _)
    rw [((M.joint j.1).starProjection_apply_eq_zero_iff).mpr (M.side_perp h hv hj)]
    exact hz
  exact Finset.sum_induction _ _ add hz (fun j _ => hs j)

end SymmetricPair
end
end PolarHeat
