/-
The pole test for arbitrary time-dependent subtraction. If the pole
is finite, it is the unique global maximum.
-/
import AnalyticMix.Dichotomy
import CommonRay.Measure

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open MetricHeat MeasureTheory CommonRay SmallRanks
open scoped Manifold

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {ν : Measure ℝ} {ρ : ℝ → ℝ} {β : ℝ}

theorem integrable_everywhere (hn : 2 ≤ n) (hi : Centering n ν ρ)
    (hf : FinitePole n ν) (g : SU n) : Integrable (fun t => density t g - ρ t) ν := by
  rcases eq_or_ne g 1 with rfl|hg
  · exact (centering_at_pole hn hi).mpr hf
  exact (hi.formula hn hg).1

theorem decomposition (hn : 2 ≤ n) (hi : Centering n ν ρ) {g : SU n}
    (hs : g ≠ 1 ∨ FinitePole n ν) : renormalized ν ρ g =
    smallPart ν g + largePart ν g + ∫ t, CommonRay.offset 1 t - ρ t ∂ν := by
  have hh : Integrable (fun t => density t g - CommonRay.offset 1 t) ν := by
    rcases eq_or_ne g 1 with rfl | hg
    · exact (at_pole hn hi.1).mpr (hs.resolve_left (not_ne_iff.mpr rfl))
    exact mixture_integrable hn hi.1 hg
  rw [← split hi.1 g hh,renormalized,mixture,← integral_add hh hi.2]
  exact integral_congr_ae (ae_of_all _ (fun t => by ring))

theorem finite_continuous (hn : 2 ≤ n) (hi : Centering n ν ρ) (hf : FinitePole n ν) :
    Continuous (renormalized ν ρ : SU n → ℝ) := by
  have he := funext (fun g : SU n => decomposition hn hi (g := g) (Or.inr hf))
  rw [he]
  exact ((small_cont hn hf).add (large_cont hn hi.1)).add continuous_const

theorem infinite_limit (hn : 2 ≤ n) (hi : Centering n ν ρ) (hf : ¬ FinitePole n ν) :
    Tendsto (renormalized ν ρ) (𝓝[≠] (1:SU n)) atTop := by
  refine (tendsto_atTop_add_const_right _ (∫ t, CommonRay.offset 1 t - ρ t ∂ν)
    ((pole_divergence hn hi.1 hf).atTop_add
      (large_cont hn hi.1).continuousAt.continuousWithinAt)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (decomposition hn hi (g := x) (Or.inl hx)).symm

theorem finite_max (hn : 2 ≤ n) (hi : Centering n ν ρ) (hf : FinitePole n ν) (hg : g ≠ 1) :
    renormalized ν ρ g < renormalized ν ρ (1:SU n) := by
  have hg' := integrable_everywhere hn hi hf g
  have h1 := integrable_everywhere hn hi hf 1
  unfold renormalized
  apply sub_neg.mp
  rw [← integral_sub hg' h1]
  refine negative_mean hi.1.nonzero (hg'.sub h1) (hi.1.support.mono fun t ht => ?_)
  rw [sub_sub_sub_cancel_right]
  exact sub_neg.mpr (peak_strict (by omega) ht hg)

end
end HeatKernel.FirstFoot.AnalyticMix
