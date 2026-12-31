/-
The chain rule for the positive part supplies the squared spatial derivative in the trace.
-/
import PolarHeat.PositiveCurrent

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℝ}

local notation "ι" => Fin (Module.finrank ℝ V)
local notation "e" => stdOrthonormalBasis ℝ V
open Stratum

open Harmonic
variable {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}

omit [MeasurableSpace V] [BorelSpace V] in
lemma trace_current (hn : Natural R n) (hx : PDE.Free R x) (hf : ContDiff ℝ ∞ f)
    (hp : DifferentiableAt ℝ (plus f) x) (v : V) :
    traceTerm (current R n f) v x = jac R n x *
      ((fderiv ℝ (plus f) x v)^2 + plus f x *
       (second f x v v + Harmonic.drift R x v * fderiv ℝ f x v)) := by
  simp only [traceTerm,current,real_inner_smul_left,gradV_inner]
  rw [(((jac_slope hn hx v).fun_mul (fixed_line hp v)).fun_mul
    (fixed_second (hf.of_le (by decide)) x v v)).deriv]
  simp only [zero_smul,add_zero]
  rw [← plus_chain hf.continuous]
  ring

omit [MeasurableSpace V] [BorelSpace V] in
theorem divergence_current (hn : Natural R n) (hx : PDE.Free R x) (hf : ContDiff ℝ ∞ f)
    (hp : DifferentiableAt ℝ (plus f) x) :
    divergence (current R n f) x = jac R n x *
      (‖gradV (plus f) x‖^2 + plus f x * radialOp R f x) := by
  have h : (∑ i, (fderiv ℝ (plus f) x (e i))^2) = ‖gradV (plus f) x‖^2 := by
    simp_rw [sq]
    rw [gradV_sum,← gradV_inner,real_inner_self_eq_norm_sq,sq]
  change (∑ i, traceTerm _ (e i) x) = _
  simp_rw [trace_current hn hx hf hp]
  rw [← mul_sum,sum_add_distrib,h,← mul_sum,sum_add_distrib,drift_sum]
  rfl

end
end PolarHeat.Chamber
