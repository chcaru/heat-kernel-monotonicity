/-
Bound each infinitesimal action by the full eigenvalue, with the given physical metric.
-/
import PolarHeat.DirichletMotion

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped ComplexConjugate
open Complex (I)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {ev : X → E} {r : ℝ} {T : Translation X V} {A : Orbit V E}

omit [MeasurableSpace X] in
lemma component_deriv (h : ∀ x y, ev (T.move x y) = A.U x (ev y))
    (v : V) (a : E) (y : X) :
    HasDerivAt (fun s : ℝ => component ev a (T.move (s • v) y))
      (-component ev (A.tangent v a) y) 0 := by
  have he := (A.initial v (ev y)).inner ℂ (hasDerivAt_const (0:ℝ) a)
  rw [inner_zero_right,zero_add] at he
  simp only [component,h]
  rwa [← eq_neg_of_add_eq_zero_right (A.skew v (ev y) a)]

theorem Dirichlet.action (d : Dirichlet μ ev r)
    (h : ∀ x y, ev (T.move x y) = A.U x (ev y)) : A.Energy r := by
  intro v a
  obtain ⟨g,hg,hf,hi,he⟩ := d.energy a
  obtain ⟨hf',he'⟩ := d.norm (A.tangent v a)
  have hl (y : X) : ‖component ev (A.tangent v a) y‖ ^ 2 ≤ g y ^ 2 * ‖v‖ ^ 2 := by
    have hb := T.bound (hg y) _ _ (hf y) (component_deriv h v a y)
    rw [norm_neg] at hb
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hg _) (norm_nonneg _))).mpr hb
  have hu := integral_mono hf' (hi.mul_const (‖v‖ ^ 2)) hl
  rw [he', integral_mul_const,he,mul_right_comm] at hu
  exact hu
end
end PolarHeat
