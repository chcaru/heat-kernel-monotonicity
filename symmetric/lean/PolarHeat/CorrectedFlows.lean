/-
Exponentiate the two commuting families. Both sides shift the pole along the prescribed geodesic.
-/
import PolarHeat.SideCorrection
import PolarHeat.SymmetricOrbit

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
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

open NormedSpace
namespace SideCorrection
variable {M} {D : T →L[ℝ] H →L[ℝ] H} (d : M.SideCorrection D)
include d

lemma diagonal (v : T) : Commute (M.P v) (D v) := by
  have e := d.opposite v v
  rw [Bracket.add_left,Bracket.sub_right,Bracket.sub_right,Bracket.self,Bracket.self,
    Bracket.flip (D v),zero_sub,sub_zero,← neg_add,neg_eq_zero] at e
  have h : ⁅M.P v,D v⁆ = 0 := by
    apply smul_right_injective (H →L[ℝ] H) (two_ne_zero (α := ℝ))
    dsimp only
    rw [two_smul,smul_zero,e]
  rwa [Ring.lie_def,sub_eq_zero,← commute_iff_eq] at h

lemma left_mem (v : T) : exp (M.P v + D v) ∈ M.G := by
  simpa only [finish] using M.path (M.g.add_mem (M.mem v) (d.mem v).1) 1

lemma right_mem (v : T) : exp (M.P v - D v) ∈ M.G := by
  simpa only [finish] using M.path (M.g.sub_mem (M.mem v) (d.mem v).1) 1

lemma flows (v w : T) : Commute (exp (M.P v + D v)) (exp (M.P w - D w)) := by
  have e := d.opposite v w
  rw [Ring.lie_def,sub_eq_zero,← commute_iff_eq] at e
  exact e.exp

lemma left_pole (v : T) : exp (M.P v + D v) M.o = M.point v := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  have h := (M.K_path (d.mem v) 1).2
  rw [finish] at h
  rw [exp_add_of_commute (d.diagonal v),mul_apply_eq_comp,h]
  rfl

lemma right_pole (v : T) : exp (M.P v - D v) M.o = M.point v := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  have h := (M.K_path (M.k.neg_mem (d.mem v)) 1).2
  rw [finish] at h
  rw [sub_eq_add_neg,exp_add_of_commute (d.diagonal v).neg_right,mul_apply_eq_comp,h]
  rfl

end SideCorrection

end SymmetricPair
end
end PolarHeat
