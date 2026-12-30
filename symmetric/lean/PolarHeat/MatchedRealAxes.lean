/-
The intrinsic axes for the real B3 case.
-/
import PolarHeat.MatchedBRange
import PolarHeat.ThreeShortAxes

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

theorem B_axes {n : ℕ} (a : Family ρ s 0 1 f Q) (hn : 0 < n) (hn' : (n:ℝ) = s) :
    M.ThreeAxes (fun i => π • A (rescale ρ (f i))) (π^2*ρ⁻¹) n := by
  have hs' : 0 < s := hn' ▸ Nat.cast_pos.mpr hn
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
  have he (i j) (hij : i ≠ j) : (finrank ℝ (M.rootSpace (P i+P j)) : ℝ) = 1 := by
    have hv := middle_value a.rows a.frame hij
    have hh := (M.matched_active h d g (a.middle.trans_eq hv.symm)).trans hv
    rw [map_add,smul_add] at hh
    exact hh
  have hd (i j) (hij : i ≠ j) : (finrank ℝ (M.rootSpace (P i-P j)) : ℝ) = 1 := by
    have hv := difference_value a.rows a.frame hij
    have hh := (M.matched_active h d g (a.middle.trans_eq hv.symm)).trans hv
    rw [map_sub,smul_sub] at hh
    exact hh
  refine ⟨h,hp,hs,fun {i j} => ho i j,hn,fun i => ?_,fun {i j} hij => ?_,fun {i j} hij => ?_,
    M.B_gap h d g a⟩
  · exact Nat.cast_injective (R := ℝ) ((hu i).trans hn'.symm)
  · exact_mod_cast he i j hij
  · exact_mod_cast hd i j hij

end SymmetricPair
end
end PolarHeat
