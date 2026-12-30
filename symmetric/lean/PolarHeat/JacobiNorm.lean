/-
The norm square of the transported derivative is exactly the Jacobi frame form.
-/
import PolarHeat.RootFrame
import PolarHeat.SincDifferential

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

theorem flat_component (v : F) (z : T) :
    F.starProjection (M.jacobi h v z) = F.starProjection z := by
  have he (j : M.Root F) : F.starProjection ((M.joint j.1).starProjection z) = 0 := by
    have hi := congrArg (fun W : Submodule ℝ T => W.starProjection) (M.joint_zero h)
    rw [← hi]
    exact M.disjoint h (Ne.symm j.2.1) _ ((M.joint j.1).starProjection_apply_mem _)
  rw [M.jacobi_apply,map_add,map_sum,starProjection_eq_self_iff.mpr
    (F.starProjection_apply_mem z)]
  simp only [map_smul,he,smul_zero,Finset.sum_const_zero,add_zero]

theorem root_component (v : F) (z : T) :
    (M.joint i.1).starProjection (M.jacobi h v z) =
      sinc ⟪M.weight h i,v⟫ • (M.joint i.1).starProjection z := by
  classical
  have he : (M.joint i.1).starProjection (F.starProjection z) = 0 :=
    M.disjoint h i.2.1 _ (by rw [M.joint_zero h];exact F.starProjection_apply_mem z)
  rw [M.jacobi_apply,map_add,he,zero_add,map_sum,Finset.sum_eq_single i,map_smul,
    starProjection_eq_self_iff.mpr ((M.joint i.1).starProjection_apply_mem _)]
  · intro j _ hj
    rw [map_smul,M.disjoint h (fun h => hj (Subtype.ext h.symm)) _
      ((M.joint j.1).starProjection_apply_mem z),smul_zero]
  simp

theorem jacobi_norm (v : F) (z : T) :
    ‖M.jacobi h v z‖^2 = (M.frame h).form v z := by
  rw [M.parseval h (M.jacobi h v z),M.flat_component,JacobiFrame.form]
  have he := congrArg (fun W : Submodule ℝ T => W.starProjection z) (range_subtype F)
  rw [← he]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [M.root_component h j,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,M.pairing h j v]
  rfl

end SymmetricPair
end
end PolarHeat
