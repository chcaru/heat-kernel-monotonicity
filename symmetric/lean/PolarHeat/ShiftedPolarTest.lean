/-
Pairing the shifted polar Laplacian against any regular eigenfunction multiplies the coefficient by one plus its rate.
-/
import PolarHeat.StablePolarOperator
import PolarHeat.PolarGreenTest

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

/-- Identity minus the nonpositive radial generator. -/
def shiftedOp (R : ι → Factor V) (f : V → ℝ) := fun x => f x - regularOp R f x

omit [MeasurableSpace V] [BorelSpace V] in
lemma SmoothFlat.shiftedOp (h : SmoothFlat R L f) (p : CentralForm R L) (w : Weyl R) :
    SmoothFlat R L (Harmonic.shiftedOp R f) := by
  have ha := h.op p w
  exact ⟨h.smooth.sub ha.smooth,fun x z hz => congrArg₂ (· - ·) (h.periodic x z hz)
    (ha.periodic x z hz),fun k y => congrArg₂ (· - ·) (h.invariant k y) (ha.invariant k y)⟩

theorem Average.pair_residual (b : Average L μ K) (p : CentralForm R L)
    (hn : Natural R n) (hu : RadialEigen R L t g) (h : SmoothFlat R L f) :
    (∫ x, jac R n x * g x * (shiftedOp R f x - (t+1) * f x) ∂μ) = 0 := by
  have hk : ClassicalPart R f (fun x => -regularOp R f x) := by
    refine ⟨by simpa using contDiff_infty.mp h.smooth 2,fun x hx => ?_⟩
    rw [neg_neg,regularOp_eq h.smooth hx]
  have hv : Continuous (fun y => -regularOp R f y) := (h.op_smooth p).continuous.neg
  have hi := b.test_classical p hn hu h.periodic hv hk
  have hc : Continuous (fun y => jac R n y * g y) := (jac_limited R n).1.mul hu.smooth.continuous
  have he : (fun x => jac R n x * g x * (shiftedOp R f x - (t+1) * f x)) =
      fun x => jac R n x * g x * -regularOp R f x - t * (jac R n x * g x * f x) := by
    funext x
    unfold shiftedOp
    ring
  rw [he,integral_sub,integral_const_mul,hi,sub_self]
  · exact b.integrable (hc.mul hv)
  exact (b.integrable (hc.mul h.smooth.continuous)).const_mul _
end
end PolarHeat.Harmonic
