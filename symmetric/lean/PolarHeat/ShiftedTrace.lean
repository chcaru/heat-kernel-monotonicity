/-
The Euclidean Laplacian on a finite spectral expansion, uniformly in the phase.
-/
import PolarHeat.ShiftedWaves

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

variable {S : Set V} {A B C D : Functional V}

variable {θ : ℝ}

namespace PositiveSum
variable (hA : PositiveSum R S A)
include hA

lemma slope (θ : ℝ) (x v : V) : fderiv ℝ (evaluate A θ) x v =
    A (fun w => -(2*π*⟪w,v⟫) * Real.sin (2*π*⟪w,x⟫-θ)) := by
  apply (fixed_line ((hA.eval_smooth θ).differentiable (by simp) _) v).unique
  refine hA.derivative (f := fun w t => tone θ w (x+t • v)) fun w => ?_
  simpa only [tone,zero_smul,add_zero,neg_mul,mul_neg,mul_comm] using
    ((Packet.line x w v).sub_const θ).cos

lemma diagonal (θ : ℝ) (x v : V) : second (evaluate A θ) x v v =
    A (fun w => -(2*π)^2 * tone θ w x * ⟪v,w⟫^2) := by
  have he := fixed_second
    (show ContDiff ℝ 2 (evaluate A θ) by simpa using contDiff_infty.mp (hA.eval_smooth θ) 2)
    x v v
  simp_rw [hA.slope] at he
  apply he.unique
  refine hA.derivative
    (f := fun w t => -(2*π*⟪w,v⟫)*Real.sin (2*π*⟪w,x+t • v⟫-θ)) fun w => ?_
  convert! ((Packet.line x w v).sub_const θ).sin.const_mul (-(2*π*⟪w,v⟫)) using 1
  simp only [tone,zero_smul,add_zero,real_inner_comm v w]
  ring

lemma trace [FiniteDimensional ℝ V] (θ : ℝ) (x : V) :
    (∑ i, let v := stdOrthonormalBasis ℝ V i; second (evaluate A θ) x v v) =
    A (fun w => -(2*π)^2 * tone θ w x * ‖w‖^2) := by
  simp only [hA.diagonal]
  rw [← map_sum]
  congr 1
  ext w
  rw [Finset.sum_apply,← mul_sum,OrthonormalBasis.sum_sq_inner_right]

end PositiveSum

end
end PolarHeat.Harmonic
