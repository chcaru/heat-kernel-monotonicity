/-
A linear isotropy correction giving mutually commuting left and right generators.
-/
import PolarHeat.DoubleRootRotation
import PolarHeat.BladeCommutators
import PolarHeat.BracketSums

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

structure SideCorrection (D : T →L[ℝ] H →L[ℝ] H) : Prop where
  mem : ∀ v, D v ∈ M.k
  opposite : ∀ v w, ⁅M.P v + D v,M.P w - D w⁆ = 0

lemma side_of_basis {ι : Type} [Fintype ι] (u : Basis ι ℝ T)
    (D : T →L[ℝ] H →L[ℝ] H) (h : ∀ v, D v ∈ M.k)
    (hb : ∀ i j, ⁅M.P (u i) + D (u i),M.P (u j) - D (u j)⁆ = 0) :
    M.SideCorrection D := by
  refine ⟨h,fun v w => ?_⟩
  change ⁅(M.P + D) v,(M.P - D) w⁆ = 0
  rw [← u.sum_repr v,← u.sum_repr w,map_sum,map_sum,Bracket.sum_left]
  apply Finset.sum_eq_zero
  intro i _
  rw [Bracket.sum_right]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,map_smul,Bracket.smul_left,Bracket.smul_right,
    _root_.add_apply,_root_.sub_apply,hb,smul_zero,smul_zero]

variable [FiniteDimensional ℝ T]
theorem DoubleAxes.sides {X : Fin 3 → F} {r : ℝ} (h : M.DoubleAxes X r)
    (dim : finrank ℝ T = 21) : ∃ D, M.SideCorrection D := by
  obtain ⟨f,o,b,A,d⟩ := h.six_rotation
  refine ⟨d.correction dim,M.side_of_basis (d.basis dim) _ (d.correction_mem dim) ?_⟩
  intro i j
  rw [d.correction_eq,d.correction_eq,d.basis_apply,d.basis_apply,d.opposite_basis]

end SymmetricPair
end
end PolarHeat
