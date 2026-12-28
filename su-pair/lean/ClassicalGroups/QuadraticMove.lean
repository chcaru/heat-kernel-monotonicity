/-
The quadratic test for the spectral mean energy. The sums include collisions with zero weight.
-/
import ClassicalGroups.MoveSymmetry

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Moves
noncomputable section

open Weyl Transitions

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


def polynomial (c d e z : ℝ) := c*z^2 + d*z + e

def payment (c d e t : ℝ) (m : Label n) (i : Fin n) :=
  joint t m i * polynomial c d e (change m.val i)

theorem pay (c d e t : ℝ) (m : Label n) (i : Fin n) :
    payment c d e t m i =
      mass t m.val * (A (Moves.scalar m.val) univ i * polynomial c d e (change m.val i)) := by
  by_cases h : size m.val = 0
  · simp [payment,joint,Transitions.mass,h]
  rw [payment,joint,step_ratio ((nonsingular _).mp h),Transitions.mass]
  ring

theorem payment_sum (c d e t : ℝ) (m : Label n) (hn : 0 < n) :
    ∑ i, payment c d e t m i = (4*c) * Winding.tilted 1 t m.val +
      (n*polynomial c d e (first n)) * mass t m.val := by
  simp_rw [pay,← mul_sum]
  by_cases h : size m.val = 0
  · simp [Winding.tilted,Transitions.mass,h]
  obtain ⟨h0,h1,h2⟩ := conditional ((nonsingular _).mp h) hn
  simp only [polynomial,mul_add,mul_left_comm _ c,mul_left_comm _ d,sum_add_distrib,
    ← mul_sum,← sum_mul,h2,h1,h0,Winding.tilted,pow_one]
  ring

theorem pole_sum (b : Fin n) (ht : 0 < t) :
    HasSum (fun m : Label n => mass t m.val) (Middle.pole n t) := by
  have hh : ∀ m : Fin n → ℤ, cosine 0 m = 1 := by
    intro m
    simp [cosine,Transitions.root,Turns.phase]
  simpa only [Transitions.wave,hh,one_mul,Transitions.mass,Winding.scalar_zero,Middle.pole] using central_sum b 0 ht

theorem energy_sum (b : Fin n) (ht : 0 < t) :
    HasSum (fun m : Label n => Winding.tilted 1 t m.val) (-deriv (Middle.pole n) t) := by
  have he : (∑' m : Label n, Winding.tilted 1 t m.val) =
      -deriv (fun r => density r (Transitions.scalar b 0)) t := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum,Complex.ofReal_neg,← Winding.spectrum_one b ht,Winding.spectrum]
    exact tsum_congr fun m => by simp [Winding.signal,Winding.character,Weyl.freq]
  simp only [Winding.scalar_zero] at he
  rw [show -deriv (Middle.pole n) t = _ from he.symm]
  exact (Winding.tilted_sum b ht 1).hasSum

theorem paid (b : Fin n) (ht : 0 < t) (c d e : ℝ) :
    HasSum (fun m : Label n => ∑ i, payment c d e t m i)
      ((4*c) * -deriv (Middle.pole n) t +
        (n*polynomial c d e (first n))*Middle.pole n t) := by
  refine (((energy_sum b ht).mul_left (4*c)).add
    ((pole_sum b ht).mul_left (n*polynomial c d e (first n)))).congr_fun fun m => ?_
  exact payment_sum c d e t m (Fin.pos b)
end
end HeatKernel.FirstFoot.Moves
