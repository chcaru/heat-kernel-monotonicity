/-
The derivative of the regular factor in the wall direction gives the mixed logarithmic correction.
-/
import PolarHeat.PrincipalProduct
import PolarHeat.WallMoment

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

variable (A : ProductGerm R q)

theorem shift_vector (R : ι → Factor V) (q d : V) :
    Face.linearTerm R q (wallVector R q) d = shift R q d := by
  simp only [shift,Face.linearTerm,wallVector,inner_sum,real_inner_smul_right,
    mul_sum,sum_mul,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def ProductGerm.drift (d : V) (s : ℝ) :=
  fderiv ℝ A.val (q+s • d) (wallVector R q) / A.val (q+s • d)

theorem ProductGerm.drift_smooth (d : V) : ContDiff ℝ ∞ (A.drift d) :=
  ((smoothD A.smooth (wallVector R q)).div A.smooth (fun z => (A.pos z).ne')).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))

theorem ProductGerm.drift_deriv (d : V) :
    HasDerivAt (A.drift d) (shift R q d) 0 := by
  have ht : Tendsto (fun s : ℝ => q+s • d) (𝓝 0) (𝓝 q) := by
    simpa using (show Continuous (fun s : ℝ => q+s • d) by fun_prop).tendsto 0
  have hh : A.drift d =ᶠ[𝓝 0] (fun s : ℝ =>
      deriv (fun u : ℝ => logProduct R q (q+s • d + u • wallVector R q)) 0) := by
    filter_upwards [ht.eventually A.germ.eventuallyEq_nhds] with s hs
    let x := q + s • d
    let v := wallVector R q
    have hv : Tendsto (fun u : ℝ => x + u • v) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun u : ℝ => x+u • v) by fun_prop).tendsto 0
    symm
    apply HasDerivAt.deriv
    have hd := (fixed_line (A.smooth.differentiable (by simp) x) v).log (A.pos _).ne'
    rw [zero_smul,add_zero] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [hv.eventually hs] with u hu
    simp only [hu,log_exp,x,v]
  have he := hh.deriv_eq
  rw [log_mixed,shift_vector] at he
  exact he ▸ ((A.drift_smooth d).differentiable (by simp) 0).hasDerivAt
end
end PolarHeat.Stratum
