/-
Translation in the turn amounts to a signed integer reindexing of the Laurent coefficients.
-/
import FirstFoot.IntegralTurn
import FirstFoot.IndexedWeights

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t : ℝ}

theorem wave_ne (σ : ℕ) (p : ℤ) : wave σ p ≠ 0 :=
  left_ne_zero_of_mul_eq_one (wave_sq σ p)

theorem coeff_turn (m : ℕ) (ht : 0 < t) (p : ℤ) (y : ℝ) :
    Edge.coeff m t (y+p) = wave m p • slide p (Edge.coeff m t y) := by
  refine (Edge.coeff_spec m ht (y+p)).unique fun x => ?_
  rw [integral_eval]
  have hs := (Equiv.addRight p).hasSum_iff.mpr (Edge.coeff_spec m ht y x)
  refine (hs.mul_left _).congr_fun fun k => ?_
  rw [Function.comp_apply,Equiv.coe_addRight,Pi.smul_apply,smul_eq_mul,slide,Int.cast_add,
    show (k:ℝ)+p+y=k+(y+p) by ring]
  ring

theorem middle_turn (m : ℕ) (ht : 0 < t) (p : ℤ) (y : ℝ) :
    middle m ht (y+p) = wave m p • slide p (middle m ht y) := by
  funext k
  rw [← Edge.coeff_eq,coeff_turn m ht,Pi.smul_apply,Pi.smul_apply,slide,slide,
    ← Edge.coeff_eq,add_right_comm]

theorem weights_turn (m p : ℕ) (ht : 0 < t) (y x : ℝ) :
    weights m ht (y+p) x = weightsFrom m p ht y x := by
  rw [weights,weightsFrom,← Int.cast_natCast p,middle_turn,stretch_smul,smul_smul,
    Pi.smul_apply,smul_eq_mul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (wave_ne m p),mul_one]
  simp only [slide,zero_add]

theorem tau_turn (m p : ℕ) (ht : 0 < t) (y x : ℝ) :
    tauAt m ht (y+p) x = tailFrom m p ht y x := by
  funext h
  rw [tauAt,tailFrom,add_right_comm,weights_turn]

end Gaussian

end
end HeatKernel.FirstFoot
