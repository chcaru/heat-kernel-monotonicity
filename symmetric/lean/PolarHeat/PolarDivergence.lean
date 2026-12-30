/-
The radial operator is the divergence for the polar weight.
-/
import PolarHeat.WeightedDivergence
import PolarHeat.FluxTrace
import PolarHeat.LogPolarDensity

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Harmonic
variable {n : ι → ℕ}

omit [FiniteDimensional ℝ V] in
lemma jac_slope (hn : Natural R n) (hx : PDE.Free R x) (v : V) :
    HasDerivAt (fun s : ℝ => jac R n (x+s • v)) (jac R n x * Harmonic.drift R x v) 0 := by
  have h := (fixed_line ((log_smooth hn hx).differentiableAt (by simp)) v).exp
  rw [log_direction hn hx,zero_smul,add_zero,Function.comp_apply,exp_log (jac_pos n hx)] at h
  apply h.congr_of_eventuallyEq
  have hc : Continuous (fun s : ℝ => jac R n (x+s • v)) := by unfold jac Factor.phase; fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (by simpa using jac_pos n hx))]
    with s hs
  exact (exp_log hs).symm

theorem polar_div (hn : Natural R n) (hx : PDE.Free R x) (hf : ContDiff ℝ 2 f) :
    radialOp R f x = (jac R n x)⁻¹ * divergence (fun y => jac R n y • gradV f y) x := by
  rw [weighted_div hf _ _ (jac_slope hn hx),inv_mul_cancel_left₀ (jac_pos n hx).ne']
  simp only [sum_add_distrib]
  rw [drift_sum]
  rfl

end
end PolarHeat.Stratum
