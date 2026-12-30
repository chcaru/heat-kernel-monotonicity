/-
All polynomial moments are finite and the Gaussian mass of the cone is strictly positive.
-/
import PolarHeat.ConeGaussianPowers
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

def gauss (R : ι → Factor V) (q : V) (J : Finset ι) (x : V) := weight R q J x * bell x

def mass (R : ι → Factor V) (q : V) (J : Finset ι) :=
  ∫ x, gauss R q J x

omit [Fintype ι] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma gauss_cont (R : ι → Factor V) (q : V) (J : Finset ι) :
    Continuous (gauss R q J) :=
  (weight_lip R q J).continuous.mul bell_cont

omit [Fintype ι] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma gauss_nonneg (R : ι → Factor V) (q : V) (J : Finset ι) (x : V) :
    0 ≤ gauss R q J x := mul_nonneg (weight_nonneg ..) (bell_pos x).le

omit [Fintype ι] in
lemma gauss_moment (R : ι → Factor V) (q : V) (J : Finset ι) (n : ℕ) :
    Integrable (fun x => gauss R q J x * (1+‖x‖)^n) := by
  obtain ⟨C,hC,h⟩ := weight_bound R q J
  refine ((gaussian_powers (height R J + n)).const_mul C).mono'
    (((gauss_cont R q J).mul (by fun_prop)).aestronglyMeasurable) (Eventually.of_forall ?_)
  intro x
  rw [Real.norm_of_nonneg (mul_nonneg (gauss_nonneg ..) (by positivity)),gauss,pow_add]
  calc
    _ ≤ C * (1+‖x‖)^height R J * bell x * (1+‖x‖)^n := by
      have hb := bell_pos x
      gcongr
      exact h x
    _ = _ := by ring

omit [Fintype ι] in
lemma gauss_int (R : ι → Factor V) (q : V) (J : Finset ι) :
    Integrable (gauss R q J) := by simpa using! gauss_moment R q J 0

lemma mass_pos (h : StarFlow R G) (q : V) {J : Finset ι} (hj : J ⊆ incident R q) :
    0 < mass R q J := by
  have hc : ∀ᶠ x in 𝓝 (-q), ∀ i, ⟪(R i).a,q⟫ ≠ 0 → 0 < -⟪(R i).a,q⟫ * ⟪(R i).a,x⟫ := by
    rw [eventually_all]
    intro i
    by_cases hi : ⟪(R i).a,q⟫ = 0
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    have he : Continuous (fun x => -⟪(R i).a,q⟫ * ⟪(R i).a,x⟫) := by fun_prop
    have hh : 0 < -⟪(R i).a,q⟫ * ⟪(R i).a,-q⟫ := by
      rw [inner_neg_right,← sq]
      exact sq_pos_of_ne_zero (neg_ne_zero.mpr hi)
    filter_upwards [he.continuousAt.eventually (lt_mem_nhds hh)] with x hx _
    exact hx
  obtain ⟨x,hx,hf⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Measure.measure_pos_of_mem_nhds volume hc).ne'
    (ae_restrict_of_ae (ae_free h.central q))
  have hp : 0 < weight R q J x := by
    apply prod_pos
    intro i hi
    apply pow_pos
    unfold side
    split
    · exact abs_pos.mpr (hf i (hj hi))
    next hn => exact (hx i hn).trans_le (le_max_left _ _)
  exact integral_pos_of_integrable_nonneg_nonzero (gauss_cont R q J) (gauss_int ..)
    (gauss_nonneg R q J) (mul_pos hp (bell_pos x)).ne'
end
end PolarHeat.Stratum
