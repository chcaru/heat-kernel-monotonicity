/-
Separate signed contributions in angular units on normalized chamber directions.
-/
import PolarHeat.AngularJacobian

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

variable {k : ℕ} {f : Fin (k+1) → V}

def direction (f : Fin (k+1) → V) (i : Fin (k+1)) := ‖f i‖⁻¹ • f i

/-- Appendix A in angular units. The mixed entries use unit frame vectors. -/
structure AngularSigns (f : Fin (k+1) → V) (a : ι → V) : Prop where
  ordinary : JacobianSigns f (unitJac a)
  product : ∀ x, angular (unitJac a) x = ∏ i, |sin (⟪a i,x⟫/2)|
  formula : ∀ x, InteriorPoint (panels f) ((2*π)⁻¹ • x) → ∀ u v,
    4 * second (log ∘ angular (unitJac a)) x u v =
      -∑ i, ⟪a i,u⟫ * ⟪a i,v⟫ / sin (⟪a i,x⟫/2)^2
  concave : ∀ x, InteriorPoint (panels f) ((2*π)⁻¹ • x) → ∀ v,
    second (log ∘ angular (unitJac a)) x v v ≤ 0
  mixed : ∀ x, InteriorPoint (panels f) ((2*π)⁻¹ • x) → ∀ i j, i ≠ j →
    0 ≤ second (log ∘ angular (unitJac a)) x (direction f i) (direction f j)

theorem JacobianSigns.angular_signs {a : ι → V} (h : JacobianSigns f (unitJac a)) :
    AngularSigns f a := by
  have scale (x u v : V) : second (log ∘ angular (unitJac a)) x u v =
      ((2*π)⁻¹)^2 * second (log ∘ unitJac a) ((2*π)⁻¹ • x) u v :=
    second_scale (log ∘ unitJac a) (2*π)⁻¹ x u v
  refine ⟨h,angular_product a,?_,?_,?_⟩
  · intro x hx
    refine angular_formula _ (fun i hi => ?_)
    apply (h.positive _ hx).ne'
    exact prod_eq_zero (mem_univ i) (abs_eq_zero.mpr hi)
  · intro x hx v
    rw [scale]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h.concave _ hx _)
  intro x hx i j he
  rw [scale,direction,direction,second,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (h.mixed _ hx i j he)))

end
end PolarHeat.Harmonic
