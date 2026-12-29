/-
The scalar heat operator with Jacobi factors |sin(π⟪a,x⟫)|ᵐ.
At a singular hyperplane use its smooth reflection extension.
The same definition works for zero multiplicity.
-/
import PolarHeat.Derivatives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev spatial (v : V) : ℝ × V := (0, v)

abbrev clock : ℝ × V := (1, 0)

abbrev Field (V : Type) := ℝ × V → ℝ

structure Factor (V : Type) where
  a : V
  m : ℝ
  nonneg : 0 ≤ m

namespace Factor

variable (r : Factor V)

def phase (x : V) : ℝ := π * ⟪r.a,x⟫

def Singular (x : V) : Prop := sin (r.phase x) = 0

open Classical in
def drift (u : Field V) (z : ℝ × V) : ℝ :=
  if r.Singular z.2 then
    r.m / ‖r.a‖ ^ 2 * D (spatial r.a) (D (spatial r.a) u) z
  else
    r.m * π * cot (r.phase z.2) * D (spatial r.a) u z

/-- A summand of the negative Hessian of the log density in
regular directions. At zero sine division in ℝ returns zero. -/
def weight (x : V) : ℝ := r.m * π ^ 2 / sin (r.phase x) ^ 2

lemma weight_nonneg (x : V) : 0 ≤ r.weight x :=
  div_nonneg (mul_nonneg r.nonneg (sq_nonneg _)) (sq_nonneg _)

lemma drift_at_max {f : Field V} {z : ℝ × V}
    (h : ContDiff ℝ ∞ f)
    (hm : ∀ v, IsLocalMax (fun t : ℝ => f (z + t • spatial v)) 0) :
    r.drift f z ≤ 0 := by
  obtain ⟨he,hl⟩ := spatial_max h z _ (hm r.a)
  unfold drift
  split
  · exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg r.nonneg (sq_nonneg _)) hl
  rw [he, mul_zero]

lemma phase_add (x p : V) (b : ℝ) :
    r.phase (x + b • p) = r.phase x + b * (π * ⟪r.a,p⟫) := by
  rw [phase, phase, inner_add_right, real_inner_smul_right]
  ring

lemma cot_deriv (x p : V) (h : ¬r.Singular x) :
    HasDerivAt (fun t : ℝ => r.m * π * cot (r.phase (x + t • p)))
      (-r.weight x * ⟪r.a,p⟫) 0 := by
  have he : HasDerivAt (fun t : ℝ => r.phase (x + t • p)) (π * ⟪r.a,p⟫) 0 := by
    simp only [r.phase_add]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (π * ⟪r.a,p⟫)).const_add (r.phase x)
  have hn : sin (r.phase (x + (0 : ℝ) • p)) ≠ 0 := by simpa using (show sin (r.phase x) ≠ 0 from h)
  have hd := (he.cos.div he.sin hn).const_mul (r.m * π)
  simp only [cot_eq_cos_div_sin, zero_smul, add_zero] at hd ⊢
  convert! hd using 1
  rw [weight]
  have hi := sin_sq_add_cos_sq (r.phase x)
  linear_combination (r.m * π ^ 2 * ⟪r.a,p⟫ / sin (r.phase x) ^ 2) * hi

end Factor
end
end PolarHeat.PDE
