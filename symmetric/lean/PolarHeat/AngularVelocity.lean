/-
Conjugate a root rotation through the flat and evaluate its velocity on one transverse line.
-/
import PolarHeat.RootPlane
import PolarHeat.RootTurn
import PolarHeat.OrbitDifferential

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
variable {z : T} (hz : z ∈ M.joint i.1) (hn : ‖z‖ = 1)
include hz hn

theorem angular_velocity (v : F) (s : ℝ) :
    M.rotationGen h i z (M.travel v (M.point (s • z))) =
      M.travel v (fderiv ℝ M.point (s • z)
        ((-s * cos ⟪M.weight h i,v⟫) • (M.weight h i : T) +
          sin ⟪M.weight h i,v⟫ • z)) := by
  let A := M.rotationGen h i z
  have h₁ : A (M.point (s • z)) =
      fderiv ℝ M.point (s • z) (s • -(M.weight h i : T)) := by
    have hd := M.d_stabilizer (M.rotation_mem h i z) (s • z)
    rw [map_smul,M.rotation_return h i hz hn] at hd
    exact hd.symm
  have hc : Commute (M.P (s • z)) (M.P z) := by
    rw [map_smul]
    exact (Commute.refl _).smul_left s
  have h₂ : M.P z (M.point (s • z)) = fderiv ℝ M.point (s • z) z := by
    rw [M.d_commuting hc,point,← mul_apply_eq_comp,← (M.travel_commute hc).eq]
    rfl
  have ha := congrArg (M.travel v) (DFunLike.congr_fun (M.transported_generator h i hz v)
    (M.point (s • z)))
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← mul_apply_eq_comp (M.travel v) (star (M.travel v)),
    (M.unitary (M.travel_mem v)).1,_root_.add_apply,_root_.smul_apply,
    _root_.smul_apply,h₂] at ha
  unfold A at h₁
  rw [h₁] at ha
  refine ha.trans ?_
  simp only [map_smul,map_neg,map_add,smul_neg,neg_mul,neg_smul,smul_smul,mul_comm s]
end SymmetricPair
end
end PolarHeat
