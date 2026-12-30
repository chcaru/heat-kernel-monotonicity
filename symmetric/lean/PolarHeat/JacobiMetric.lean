/-
The flat and nonflat eigenvalues of the pulled back metric as bilinear identities.
-/
import PolarHeat.JacobiNorm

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

variable [FiniteDimensional ℝ T] (i : M.Root F)

open Real
variable [Fintype (M.Root F)]
include h

theorem flat_inner (a : F) (hv : v ∈ F) (z : T) :
    ⟪M.jacobi h a v,M.jacobi h a z⟫ = ⟪v,z⟫ := by
  have hi (j : M.Root F) : (M.joint j.1).starProjection v = 0 :=
    M.disjoint h j.2.1 _ (by rw [M.joint_zero h];exact hv)
  have he : M.jacobi h a v = v := by
    rw [M.jacobi_apply]
    simp only [starProjection_eq_self_iff.mpr hv,hi,smul_zero,Finset.sum_const_zero,add_zero]
  rw [he,← starProjection_eq_self_iff.mpr hv,F.inner_starProjection_left_eq_right,
    M.flat_component,F.inner_starProjection_left_eq_right]

theorem root_inner (a : F) (hv : v ∈ M.joint i.1) (z : T) :
    ⟪M.jacobi h a v,M.jacobi h a z⟫ =
      sinc (π*⟪(M.roots h i).a,a⟫)^2 * ⟪v,z⟫ := by
  classical
  let S := M.joint i.1
  have hi : F.starProjection v = 0 := by
    have he := congrArg (fun W : Submodule ℝ T => W.starProjection) (M.joint_zero h)
    rw [← he]
    exact M.disjoint h (Ne.symm i.2.1) _ hv
  have he : M.jacobi h a v = sinc ⟪M.weight h i,a⟫ • v := by
    rw [M.jacobi_apply,hi,zero_add,Finset.sum_eq_single i,starProjection_eq_self_iff.mpr hv]
    · intro j _ hj
      rw [M.disjoint h (fun h => hj (Subtype.ext h)) _ hv,smul_zero]
    simp
  have hz (u : T) : ⟪v,u⟫ = ⟪v,(M.joint i.1).starProjection u⟫ := by
    rw [← S.inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hv]
  rw [he,real_inner_smul_left,hz,M.root_component,real_inner_smul_right,← hz,M.pairing]
  ring
end SymmetricPair
end
end PolarHeat
