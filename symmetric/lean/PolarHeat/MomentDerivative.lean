/-
Exact derivative of the quadratic Gaussian coefficient by commuting directional derivatives.
-/
import PolarHeat.QuadraticMoment
import PolarHeat.PolarEquation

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

open Metric
variable [MeasurableSpace V] [BorelSpace V]

local instance formNorm : NormedAddCommGroup (Form V) := inferInstance
local instance formSpace : NormedSpace ℝ (Form V) := inferInstance

def hess (F : ℝ × V → ℝ) (s : ℝ) : Form V := fderiv ℝ (fderiv ℝ (slice F s)) 0

def trace2 (R : ι → Factor V) (q : V) (F : ℝ × V → ℝ) (s : ℝ) :=
  moment2 R q (hess F s)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma hess_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (hess F) := by
  have he : ContDiff ℝ ∞ (fun p : ℝ × V => fderiv ℝ (slice F p.1) p.2) :=
    ContDiff.fderiv (f := fun p : ℝ × V => slice F p.1)
      (h.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)
  exact ContDiff.fderiv (f := fun s => fderiv ℝ (slice F s)) he contDiff_const (by simp)

lemma trace2_smooth (R : ι → Factor V) (q : V) (h : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (trace2 R q F) := (moment2 R q).contDiff.comp (hess_smooth h)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma hess_deriv (h : ContDiff ℝ ∞ F) (s : ℝ) (z : V) :
    deriv (hess F) s z z = hess (D clock F) s z z := by
  have hs : HasDerivAt (hess F) (deriv (hess F) s) s := ((hess_smooth h).differentiable (by simp) s).hasDerivAt
  have hd := ((hs.clm_apply
    (hasDerivAt_const s z)).clm_apply (hasDerivAt_const s z))
  have hh := slice_time (smoothD (smoothD h (spatial z)) (spatial z)) s 0
  rw [commute_sq h] at hh
  simp only [map_zero,add_zero] at hd
  simp only [slice_hess h,slice_hess (smoothD h clock)] at hh
  exact hd.unique hh

lemma trace2_deriv (R : ι → Factor V) (q : V) (h : ContDiff ℝ ∞ F) (s : ℝ) :
    HasDerivAt (trace2 R q F) (trace2 R q (D clock F) s) s := by
  have hd := (moment2 R q).hasFDerivAt.comp_hasDerivAt s
    ((hess_smooth h).differentiable (by simp) s).hasDerivAt
  convert! hd using 1
  rw [trace2,moment2_eq,moment2_eq]
  exact integral_congr_ae (Eventually.of_forall fun z => congrArg (density R q z * ·)
    (hess_deriv h s z).symm)
end
end PolarHeat.Stratum
