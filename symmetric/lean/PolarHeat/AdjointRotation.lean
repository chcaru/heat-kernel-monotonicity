/-
Solve the adjoint differential equation on a two-dimensional invariant plane by differentiation.
-/
import PolarHeat.CommutatorCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

open Filter NormedSpace
open scoped Topology ContDiff

namespace PolarHeat.MatrixFlow
noncomputable section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

variable {A B C : R} {f : ℝ → R} {r : ℝ}

theorem adjoint_eq (hf : ∀ t, HasDerivAt f ⁅A,f t⁆ t) (t : ℝ) :
    flow A t * f 0 * flow A (-t) = f t := by
  let g := fun s => flow A (-s) * f s * flow A s
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    have hl : HasDerivAt (fun u => flow A (-u)) (-(flow A (-s)*A)) s := by
      simpa [Function.comp_def] using (tangent A (-s)).scomp s (hasDerivAt_id' s).neg
    have hr : HasDerivAt (flow A) (A * flow A s) s := by
      have hc : Commute (flow A s) A := ((Commute.refl A).smul_left s).exp_left
      rw [← hc.eq]
      exact tangent A s
    have ht := (hl.mul (hf s)).mul hr
    have he : (-(flow A (-s)*A) * f s + flow A (-s) * ⁅A,f s⁆) * flow A s +
        (flow A (-s) * f s) * (A * flow A s) = 0 := by
      rw [Ring.lie_def]
      noncomm_ring
    rw [← he]
    exact ht
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 0 t
  have ht : f 0 = flow A (-t) * f t * flow A t := by simpa [g] using he
  rw [ht,← mul_assoc,← mul_assoc,reverse,one_mul,mul_assoc,reverse,mul_one]

theorem plane (hb : ⁅A,B⁆ = r • C) (hc : ⁅A,C⁆ = -(r • B)) (t : ℝ) :
    flow A t * B * flow A (-t) = Real.cos (t*r) • B + Real.sin (t*r) • C := by
  let f := fun s : ℝ => Real.cos (s*r) • B + Real.sin (s*r) • C
  have hf (s) : HasDerivAt f ⁅A,f s⁆ s := by
    have hd : HasDerivAt (fun x : ℝ => x*r) r s := by
      simpa using (hasDerivAt_id' s).mul_const r
    have he := (hd.cos.smul_const B).add (hd.sin.smul_const C)
    rw [show f s = _ from rfl,Bracket.add_right,Bracket.smul_right,Bracket.smul_right,hb,hc,
      smul_neg,smul_smul,smul_smul,← neg_smul,← neg_mul,add_comm]
    exact he
  simpa [f] using adjoint_eq hf t

end
end PolarHeat.MatrixFlow
