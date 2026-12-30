/-
The range and endpoint restriction on B₃ multiplicities in any matching root chart.
-/
import PolarHeat.SignedDifferenceValue
import PolarHeat.LargerMultiplicity
import PolarHeat.AxisEqualBound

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
    (d : Simple Q) (g : JacobiFrame.RootMatch Q (M.roots h) A)

variable {ρ m s : ℝ} {f : Fin (2+1) → W}

open ClassicalType
include d g

theorem B_range (a : Family ρ s 0 m f Q) (hs' : 0 < s) :
    m ≤ s ∧ (m = s → m ≤ 2) ∧ ∃ n : ℕ, 0 < n ∧ (n:ℝ) = s := by
  let p := rescale ρ ∘ f
  let P := fun i => π • A (p i)
  have hp := mul_pos (sq_pos_of_pos pi_pos) a.frame.pos
  have hs (i) : ‖P i‖^2 = π^2*ρ⁻¹ := by unfold P;rw [scaled_norm,a.frame.norm_sq]
  have ho (i j) (hij : i ≠ j) : ⟪P i,P j⟫ = 0 := by
    unfold P
    rw [real_inner_smul_left,real_inner_smul_right,A.inner_map_map,a.frame.ortho hij,mul_zero,mul_zero]
  have hu (i) : (finrank ℝ (M.rootSpace (P i)) : ℝ) = s := by
    have he := axis_value a.rows a.frame i
    exact (M.matched_active h d g ((hs').trans_eq he.symm)).trans he
  have he (i j) (hij : i ≠ j) : (finrank ℝ (M.rootSpace (P i+P j)) : ℝ) = m := by
    have hv := middle_value a.rows a.frame hij
    have hh := (M.matched_active h d g (a.middle.trans_eq hv.symm)).trans hv
    rw [map_add,smul_add] at hh
    exact hh
  have hd (i j) (hij : i ≠ j) : (finrank ℝ (M.rootSpace (P i-P j)) : ℝ) = m := by
    have hv := difference_value a.rows a.frame hij
    have hh := (M.matched_active h d g (a.middle.trans_eq hv.symm)).trans hv
    rw [map_sub,smul_sub] at hh
    exact hh
  have hv (i) : 0 < finrank ℝ (M.rootSpace (P i)) := by
    exact_mod_cast (show (0:ℝ) < finrank ℝ (M.rootSpace (P i)) by rwa [hu])
  have ho' := ho 0 1 (by decide)
  have hr := he 0 1 (by decide)
  refine ⟨?_,fun he' => ?_,_,hv 0,hu 0⟩
  · have ha := (M.axis_string hp (M.B_gap h d g a) (hs 0) (hs 1) ho').dimension h (hv 1)
    rw [add_sub_cancel_right] at ha
    rw [← hr,← hu 0]
    exact_mod_cast ha
  rw [← hr]
  exact_mod_cast M.axis_equal_bound hp (M.B_gap h d g a) (hs 0) (hs 1) ho' h
    (Nat.cast_injective (R := ℝ) (hr.trans (he'.trans (hu 0).symm)))
    (Nat.cast_injective (R := ℝ) ((hd 0 1 (by decide)).trans (he'.trans (hu 0).symm))) (hv 0) (hv 1)

end SymmetricPair
end
end PolarHeat
