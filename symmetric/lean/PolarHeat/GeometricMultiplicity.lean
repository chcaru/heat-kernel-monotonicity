/-
Resolve the multiplicity tie intrinsically, without a list of symmetric pairs.
-/
import PolarHeat.TieRadius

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

open PDE Real
variable [FiniteDimensional ℝ T] (h : M.Flat F)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι : Type} [Fintype ι] {Q : ι → Factor W} {A : W ≃ₗᵢ[ℝ] F}
    (d : Dynkin.System Q) (g : JacobiFrame.RootMatch Q (M.roots h) A)

include d g in
theorem tie : Dynkin.Signed.Tie Q := by
  intro ρ m p hm f
  let P := fun i => π • A (p i)
  have hp := mul_pos (sq_pos_of_pos pi_pos) f.pos
  have hs (i) : ‖P i‖^2 = π^2*ρ := by unfold P; rw [scaled_norm,f.norm_sq]
  have ho (i j) (hij : i ≠ j) : ⟪P i,P j⟫ = 0 := by
    unfold P
    rw [real_inner_smul_left,real_inner_smul_right,A.inner_map_map,f.ortho hij,mul_zero,mul_zero]
  have hu (i) : (finrank ℝ (M.rootSpace (P i)) : ℝ) = 2*m := by
    have ht : 0 < Dynkin.mult Q (p i) := by rw [f.axes];linarith
    exact (M.active_rank h d g ht).trans (f.axes _)
  have he (i j) (hij : i ≠ j) : (finrank ℝ (M.rootSpace (P i+P j)) : ℝ) = m := by
    have ht : 0 < Dynkin.mult Q (p i+p j) := by rw [f.plus _ _ hij];exact hm
    have hh := (M.active_rank h d g ht).trans (f.plus _ _ hij)
    rw [map_add,smul_add] at hh
    exact hh
  exact M.axis_tie hp (M.tie_gap h d g f) (hs 0) (hs 1) (hs 2)
    (ho 0 1 (by decide)) (ho 0 2 (by decide)) (ho 1 2 (by decide)) h hm
    (he 0 2 (by decide)) (hu 2) (he 0 1 (by decide)) (hu 0)
end SymmetricPair
end
end PolarHeat
