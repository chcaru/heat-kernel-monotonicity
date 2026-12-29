/-
The off-cut amplitude, its logarithmic derivative and the
curvature operator seen by a shortest mixed midpoint.
-/
import PolarHeat.JacobiLog
import PolarHeat.RadialOperator

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} [Fintype ι] (R : ι → Factor V)

def logAmp (x : V) := ∑ i, (R i).m / 2 * logFactor ⟪(R i).a,x⟫

def amp (x : V) := exp (logAmp R x)

def ampSlope (x v : V) :=
  ∑ i, (R i).m / 2 * fSlope ⟪(R i).a,x⟫ * ⟪(R i).a,v⟫

def curvature (z : V) : V := ∑ i, ((R i).m * ⟪(R i).a,z⟫) • (R i).a

lemma logAmp_deriv {x : V} (v : V)
    (hx : ∀ i, ⟪(R i).a,x⟫ = 0 ∨ sin (π * ⟪(R i).a,x⟫) ≠ 0) :
    HasDerivAt (fun t : ℝ => logAmp R (x + t • v)) (ampSlope R x v) 0 := by
  unfold logAmp ampSlope
  apply HasDerivAt.fun_sum
  intro i _
  have he : HasDerivAt (fun t : ℝ => ⟪(R i).a,x + t • v⟫) ⟪(R i).a,v⟫ 0 := by
    simp only [inner_add_right, real_inner_smul_right]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ⟪(R i).a,v⟫).const_add ⟪(R i).a,x⟫
  simpa only [Function.comp_def, mul_assoc, smul_eq_mul] using!
    ((logFactor_deriv (hx i)).comp_of_eq 0 he (by simp)).const_mul ((R i).m / 2)

lemma amp_deriv {x : V} (v : V)
    (hx : ∀ i, ⟪(R i).a,x⟫ = 0 ∨ sin (π * ⟪(R i).a,x⟫) ≠ 0) :
    HasDerivAt (fun t : ℝ => amp R (x + t • v)) (amp R x * ampSlope R x v) 0 := by
  simpa only [zero_smul, add_zero, amp] using (logAmp_deriv R v hx).exp

lemma half_slope (a : ℝ) (h : a = 0 ∨ a = 1 ∨ a = -1) :
    fSlope (1/2 * a) = 2 * a := by
  rcases h with h|h|h <;> subst a <;>
    norm_num [fSlope, cot_eq_cos_div_sin, show π * (1/2) = π/2 by ring, cos_pi_div_two]

lemma half_amp (z : V) (h : ∀ i,
    ⟪(R i).a,z⟫ = 0 ∨ ⟪(R i).a,z⟫ = 1 ∨ ⟪(R i).a,z⟫ = -1) (v : V) :
    ampSlope R ((1/2 : ℝ) • z) v = ⟪curvature R z,v⟫ := by
  rw [ampSlope, curvature, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, half_slope _ (h i)]
  ring
end
end PolarHeat.PDE
