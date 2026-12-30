/-
Differentiate the averaged amplitude in the independent tangential parameter.
-/
import PolarHeat.MomentDerivative
import PolarHeat.CompactTranslation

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

def average (R : ι → Factor V) (q : V) (F : ℝ × V → ℝ) (r s : ℝ) :=
  ∫ z, density R q z * F (s,r • z)

lemma average_int (R : ι → Factor V) (q : V) (h : Continuous F)
    (k : HasCompactSupport F) (r s : ℝ) :
    Integrable (fun z => density R q z * F (s,r • z)) := by
  obtain ⟨C,hC⟩ := k.exists_bound_of_continuous h
  exact density_bound R q (h.comp (by fun_prop)) (C := C) (n := 0) fun z => by
    simpa using hC (s,r • z)

lemma average_deriv (R : ι → Factor V) (q : V) (h : ContDiff ℝ ∞ F)
    (k : HasCompactSupport F) (r s : ℝ) :
    HasDerivAt (average R q F r) (average R q (D clock F) r s) s := by
  obtain ⟨C,hC⟩ := (k.fderiv_apply ℝ clock).exists_bound_of_continuous
    (smoothD h clock).continuous
  have hd : HasCompactSupport (D clock F) := k.fderiv_apply ℝ _
  have he (x : V) (t : ℝ) (_ : t ∈ Set.univ) :
      ‖density R q x * D clock F (t,r • x)‖ ≤ ‖density R q x‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => density R q z * F (s,r • z))
    (F' := fun s z => density R q z * D clock F (s,r • z))
    (bound := fun z => ‖density R q z‖ * C) univ_mem
    (Eventually.of_forall fun t => (average_int R q h.continuous k r t).aestronglyMeasurable)
    (average_int R q h.continuous k r s)
    (average_int R q (smoothD h clock).continuous hd r s).aestronglyMeasurable
    (Eventually.of_forall he) ((gauss_int ..).norm.mul_const C)
    (Eventually.of_forall fun z t _ => (slice_time h t (r • z)).const_mul _)).2

lemma average_reg (R : ι → Factor V) (q : V) (h : ContDiff ℝ ∞ F)
    (k : HasCompactSupport F) (r : ℝ) : ContDiff ℝ 1 (average R q F r) := by
  have hk : HasCompactSupport (D clock F) := k.fderiv_apply ℝ _
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (average_deriv R q h k r s).differentiableAt,?_⟩
  rw [show deriv (average R q F r) = average R q (D clock F) r from
    funext fun s => (average_deriv R q h k r s).deriv]
  exact continuous_iff_continuousAt.mpr fun s =>
    (average_deriv R q (smoothD h clock) hk r s).continuousAt
end
end PolarHeat.Stratum
