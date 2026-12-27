/-
The initial part of the integral either extends continuously or
blows up from every direction, including on singular strata.
-/
import AnalyticMix.Pole
import AnalyticMix.Fatou
import CommonRay.Measure

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open MetricHeat MeasureTheory CommonRay SmallRanks
open scoped Manifold

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {ν : Measure ℝ} {ρ : ℝ → ℝ} {β : ℝ}

def smallPart (ν : Measure ℝ) (x : SU n) := ∫ t in Set.Ioo 0 1, density t x ∂ν

def largePart (ν : Measure ℝ) (x : SU n) :=
  ∫ t in Set.Ici 1, density t x - CommonRay.offset 1 t ∂ν

theorem small_cont (hn : 2 ≤ n) (hi : FinitePole n ν) :
    Continuous (smallPart ν : SU n → ℝ) := by
  have hp : 0 < n := by omega
  apply continuous_iff_continuousAt.mpr
  intro g
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun x : SU n => fun t => density t x)
    (fun t => density t (1:SU n)) (Eventually.of_forall (early_measurable hn ν))
    (Eventually.of_forall fun x => ?_) ((diagonal_test hn).mpr hi) ?_
  · filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs,abs_of_pos (density_pos hp ht.1 _)]
    by_cases hx : x = 1
    · rw [hx]
    exact (peak_strict hp ht.1 hx).le
  filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioo] with t ht
  exact (density_cont hp ht.1).tendsto _

theorem large_cont (hn : 2 ≤ n) (hν : Admissible n ν) :
    Continuous (largePart ν : SU n → ℝ) := by
  obtain ⟨C,_,hc⟩ := density_decay hn
  apply continuous_iff_continuousAt.mpr
  intro g
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun x : SU n => fun t => density t x - CommonRay.offset 1 t)
    (fun t => C * CommonRay.envelope n 1 t)
    (Eventually.of_forall fun x => ((kernel_bounds hn).measurable hν x).restrict)
    (Eventually.of_forall fun x => ?_) ((hν.moment 1 zero_lt_one).const_mul C).restrict ?_
  · filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ici] with t ht
    have hh : 1 ≤ t := ht
    rw [Real.norm_eq_abs,CommonRay.offset,if_pos hh,CommonRay.envelope,if_pos hh]
    exact hc t hh x
  filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ici] with t ht
  exact ((density_cont (by omega : 0 < n) (zero_lt_one.trans_le (Set.mem_Ici.mp ht))).sub
    continuous_const).tendsto _

theorem punctured (hn : 2 ≤ n) : (𝓝[≠] (1:SU n)).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  apply _root_.mem_closure_iff.mpr
  intro s hs h1
  obtain ⟨x,hx,hxs⟩ := approach hn (P := fun x => x ∈ s) (hs.mem_nhds h1)
  exact ⟨x,hxs,hx⟩

theorem pole_divergence (hn : 2 ≤ n) (hν : Admissible n ν) (hi : ¬ FinitePole n ν) :
    Tendsto (smallPart ν) (𝓝[≠] (1:SU n)) atTop := by
  have hp : 0 < n := by omega
  haveI := punctured hn
  refine divergent (F := fun x : SU n => fun t => density t x)
    (early_measurable hn ν) (early_measurable hn ν 1) ?_ ?_ ?_
    (mt (diagonal_test hn).mp hi)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (short_iff x ν).mp (mixture_integrable hn hν hx).integrableOn
  · intro x
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioo] with t ht
    exact density_nonneg hp ht.1 _
  filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioo] with t ht
  exact (density_cont hp ht.1).continuousAt.continuousWithinAt

theorem split (hν : Admissible n ν) (g : SU n)
    (hi : Integrable (fun t => density t g - CommonRay.offset 1 t) ν) :
    mixture ν g = smallPart ν g + largePart ν g := by
  have hd : Disjoint (Set.Ioo (0:ℝ) 1) (Set.Ici 1) :=
    Set.disjoint_left.mpr fun _ ht he => ht.2.not_ge he
  have he := setIntegral_union hd measurableSet_Ici hi.integrableOn hi.integrableOn
  rw [Set.Ioo_union_Ici_eq_Ioi zero_lt_one,
    Measure.restrict_eq_self_of_ae_mem (s := Set.Ioi 0) hν.support] at he
  refine he.trans (congrArg (· + largePart ν g) (integral_congr_ae ?_))
  filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioo] with t ht
  rw [CommonRay.offset,if_neg ht.2.not_ge,sub_zero]

end
end HeatKernel.FirstFoot.AnalyticMix
