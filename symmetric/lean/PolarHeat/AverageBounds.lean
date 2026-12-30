/-
Parameter calculus for merely C¹ compact amplitudes and a uniform size bound.
-/
import PolarHeat.GaussianAverage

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

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma C1_slope (h : ContDiff ℝ 1 F) : Continuous (D clock F) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma average_C1 (R : ι → Factor V) (q : V) (h : ContDiff ℝ 1 F)
    (k : HasCompactSupport F) (r s : ℝ) :
    HasDerivAt (average R q F r) (average R q (D clock F) r s) s := by
  obtain ⟨C,hC⟩ := (k.fderiv_apply ℝ clock).exists_bound_of_continuous
    (C1_slope h)
  have hh (t : ℝ) (x : V) : HasDerivAt (fun s => F (s,x)) (D clock F (t,x)) t :=
    (h.differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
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
    (average_int R q (C1_slope h) hd r s).aestronglyMeasurable
    (Eventually.of_forall he) ((gauss_int ..).norm.mul_const C)
    (Eventually.of_forall fun z t _ => (hh t (r • z)).const_mul _)).2

lemma average_cont (R : ι → Factor V) (q : V) (h : Continuous F)
    (k : HasCompactSupport F) (r : ℝ) : Continuous (average R q F r) := by
  obtain ⟨C,hC⟩ := k.exists_bound_of_continuous h
  apply continuous_of_dominated (bound := fun z => ‖density R q z‖ * C)
    (fun s => (average_int R q h k r s).aestronglyMeasurable) _
    ((gauss_int ..).norm.mul_const C)
  · exact Eventually.of_forall fun z => continuous_const.mul (h.comp
      (continuous_id.prodMk continuous_const))
  intro s
  apply Eventually.of_forall
  intro x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

lemma average_differentiable (R : ι → Factor V) (q : V) (h : ContDiff ℝ 1 F)
    (k : HasCompactSupport F) (r : ℝ) : ContDiff ℝ 1 (average R q F r) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (average_C1 R q h k r s).differentiableAt,?_⟩
  rw [show deriv (average R q F r) = average R q (D clock F) r from
    funext fun s => (average_C1 R q h k r s).deriv]
  exact average_cont R q (C1_slope h) (k.fderiv_apply ℝ clock) r

lemma average_size (R : ι → Factor V) (q : V) {C : ℝ} (h : ∀ z, |F z| ≤ C) (r s : ℝ) :
    |average R q F r s| ≤ μ0 R q * C := by
  unfold average μ0 mass
  rw [← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun z => abs_nonneg _) ((gauss_int ..).mul_const _)
    (Eventually.of_forall ?_))
  intro z
  dsimp only
  rw [abs_mul,abs_of_nonneg (gauss_nonneg R q _ z)]
  exact mul_le_mul_of_nonneg_left (h _) (gauss_nonneg ..)
end
end PolarHeat.Stratum
