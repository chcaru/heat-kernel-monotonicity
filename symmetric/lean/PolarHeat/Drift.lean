/-
Differentiate the actual scalar equation along a face. A singular
factor stays singular along the direction, so no derivative of an
undefined quotient is taken.
-/
import PolarHeat.RadialOperator

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Factor

variable (r : Factor V) {u : Field V} {z : ℝ × V} {p : V}

lemma drift_deriv (hu : ContDiff ℝ ∞ u) (hp : r.Singular z.2 → ⟪r.a,p⟫ = 0) :
    HasDerivAt (fun t : ℝ => r.drift u (z + t • spatial p))
      (r.drift (D (spatial p) u) z -
        r.weight z.2 * ⟪r.a,p⟫ * D (spatial r.a) u z) 0 := by
  classical
  by_cases hs : r.Singular z.2
  · have ht (t : ℝ) : r.Singular (z + t • spatial p).2 := by
      change sin (r.phase (z.2 + t • p)) = 0
      rw [phase_add, hp hs, mul_zero, mul_zero, add_zero]; exact hs
    simp only [drift, if_pos (ht _), if_pos hs, hp hs, mul_zero, zero_mul, sub_zero,
      ← commute_sq hu (spatial p) (spatial r.a)]
    exact (at_zero (smoothD (smoothD hu _) _) _ _).const_mul _
  have he := (r.cot_deriv z.2 p hs).mul (at_zero (smoothD hu (spatial r.a)) z (spatial p))
  simp only [zero_smul, add_zero, commute hu (spatial p) (spatial r.a)] at he
  simp only [drift, if_neg hs]
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ¬r.Singular (z.2 + t • p) := by
    have hc : Continuous (fun t : ℝ => sin (r.phase (z.2 + t • p))) := by
      simp only [phase_add]; fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using (show sin (r.phase z.2) ≠ 0 from hs))
  rw [show r.m * π * cot (r.phase z.2) * D (spatial r.a) (D (spatial p) u) z -
      r.weight z.2 * ⟪r.a,p⟫ * D (spatial r.a) u z =
      -r.weight z.2 * ⟪r.a,p⟫ * D (spatial r.a) u z +
      r.m * π * cot (r.phase z.2) * D (spatial r.a) (D (spatial p) u) z by ring]
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [hn] with t ht
  change r.drift u (z + t • spatial p) = _
  rw [drift, if_neg (show ¬r.Singular (z + t • spatial p).2 from ht)]
  rfl

end Factor
end
end PolarHeat.PDE
