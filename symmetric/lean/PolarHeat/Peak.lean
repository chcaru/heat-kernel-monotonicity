/-
The pole is a strict maximum modulo every full period lattice.
Analyticity on a complete line rules out a plateau on any subinterval.
-/
import PolarHeat.FlatNecessity
import PolarHeat.NoPlateau

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Module MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) {t : ℝ}

lemma ray_bound (ht : 0 < t) (x : V) (n : ι → ℤ) :
    |angle b n x| ≤ eig b n * (t/2) + ‖x‖ ^ 2 / (2*t) := by
  rw [angle, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (frequency b n) x)
    (by positivity : (0 : ℝ) ≤ 2 * π)).trans ?_
  rw [eig]
  field_simp
  nlinarith [sq_nonneg (2 * π * ‖frequency b n‖ * t - ‖x‖)]

lemma spectral_analytic (ht : 0 < t) (x : V) :
    AnalyticOnNhd ℝ (fun u : ℝ => spectral b t (u • x)) Set.univ := by
  have ha := analytic_cos_series (fun n => exp (-eig b n * t)) (fun n => angle b n x)
  have hs : Summable fun n => |exp (-eig b n * t)| * exp |angle b n x| := by
    refine Summable.of_norm_bounded ((spectral_sum b (half_pos ht)).mul_right
      (exp (‖x‖ ^ 2 / (2*t)))) fun n => ?_
    rw [abs_of_pos (exp_pos _), Real.norm_of_nonneg (by positivity), ← exp_add, ← exp_add,
      exp_le_exp]
    linarith [ray_bound b ht x n]
  have he (n : ι → ℤ) (u : ℝ) : angle b n (u • x) = angle b n x * u := by
    rw [angle, real_inner_smul_right, angle]; ring
  simpa only [spectral, he] using ha hs

lemma freq_separates (x : V) (hx : x ∉ periods b) : ∃ n, cos (angle b n x) < 1 := by
  by_contra! h
  apply hx
  rw [periods, Basis.mem_span_iff_repr_mem]
  intro i
  let n : ι → ℤ := Pi.single i 1
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp (le_antisymm (cos_le_one _) (h n))
  have he : ⟪frequency b n, x⟫ = b.repr x i := by
    rw [frequency_inner, sum_eq_single i]
    · simp [n]
    · intro j _ hj; simp [n,hj]
    · simp
  rw [angle, he, mul_comm (2 * π)] at hk
  exact ⟨k, mul_right_cancel₀ (by positivity : 2 * π ≠ 0) hk⟩

lemma spectral_peak (ht : 0 < t) {x : V} (hx : x ∉ periods b) :
    spectral b t x < spectral b t 0 := by
  obtain ⟨m,hm⟩ := freq_separates b x hx
  have he (n) : cos (angle b n 0) = 1 := by simp [angle]
  apply Summable.tsum_lt_tsum (i := m) _ _ (summable_cos b ht x) (summable_cos b ht 0)
  · intro n
    simp only [he]; exact mul_le_mul_of_nonneg_left (cos_le_one _) (exp_pos _).le
  · rw [he]; exact mul_lt_mul_of_pos_left hm (exp_pos _)


theorem flat_strict (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (ht : 0 < t) (h : Decreases (flatHeat L t)) : StrictlyDecreases (flatHeat L t) := by
  letI : MeasurableSpace V := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  obtain ⟨d,b,rfl⟩ := basis_of_periods L
  apply (strict_flat_iff _ t).mpr
  intro x hx hn
  have hx' : x ∉ periods b := by
    intro e
    have hl := hx.2 x e
    simp [hn] at hl
  refine strict_from_peak ?_ ((weak_flat_iff _ t).mp h x hx) ?_
  · rw [flatKernel, poisson_physical b ht]
    exact (show AnalyticOnNhd ℝ (fun _ : ℝ => poissFactor b (4 * t)⁻¹) Set.univ from
      fun _ _ => analyticAt_const).mul (spectral_analytic b ht x)
  · simp only [one_smul, zero_smul, flatKernel, poisson_physical b ht]
    exact mul_lt_mul_of_pos_left (spectral_peak b ht hx') (poissFactor_pos b (by positivity))
end
end PolarHeat
