/-
Both real components of the orbit polynomial solve the invariant polar eigenvalue equation.
-/
import PolarHeat.OrbitRadial

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

/-- The real invariant C² eigenspace of the regular polar differential expression.
Both periodicity and smoothness refer to the full flat, including every wall. -/
structure RadialEigen (R : ι → Factor V) (L : Submodule ℤ V) (e : ℝ) (f : V → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  periodic : Periodic L f
  invariant : ∀ k : group R, ∀ x, f (k.val x) = f x
  equation : ∀ x, Free R x → radialOp R f x = -e * f x

def ComplexEigen (R : ι → Factor V) (L : Submodule ℤ V) (e : ℝ) (F : V → ℂ) :=
  RadialEigen R L e (fun x => (F x).re) ∧ RadialEigen R L e (fun x => (F x).im)

def series (A : Functional V) (x : V) : ℂ :=
  ⟨evaluate A 0 x,evaluate A (π/2) x⟩

variable [Fintype (group R)]

theorem Polynomial.phase (h : Polynomial R L q v A) (p : CentralForm R L) (θ : ℝ) :
    RadialEigen R L (rate (energy R v)) (evaluate A θ) := by
  refine ⟨by simpa using contDiff_infty.mp (h.integral.eval_smooth θ) 2,h.integral.periodic p θ,
    fun k => h.integral.fixed k θ,fun x hx => ?_⟩
  have he := h.equation (shifted θ x)
  change _ = 0 at he
  rw [h.integral.radial p hx,← sub_eq_zero.mp he]
  unfold rate shifted evaluate
  ring

theorem Polynomial.spectrum (h : Polynomial R L q v A) (p : CentralForm R L) :
    ComplexEigen R L (rate (energy R v)) (series A) :=
  ⟨h.phase p 0,h.phase p (π/2)⟩

omit [FiniteDimensional ℝ V] in
theorem Polynomial.pole (h : Polynomial R L q v A) :
    0 < (series A 0).re ∧ (series A 0).im = 0 := by
  simp only [series,evaluate,tone,inner_zero_right,mul_zero,sub_zero,cos_zero,zero_sub,cos_neg,
    cos_pi_div_two]
  exact ⟨h.positive,map_zero A⟩

end
end PolarHeat.Harmonic
