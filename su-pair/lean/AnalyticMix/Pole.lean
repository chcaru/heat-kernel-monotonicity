/-
The moment test at the pole. Splitting at one keeps the singular
nonnegative part separate from the continuous centered tail.
-/
import AnalyticMix.Scale
import CommonRay.Mixture
import SmallRanks.Centering

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open MetricHeat MeasureTheory CommonRay SmallRanks
open scoped Manifold

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {ν : Measure ℝ} {ρ : ℝ → ℝ} {β : ℝ}

def FinitePole (n : ℕ) (ν : Measure ℝ) : Prop :=
  IntegrableOn (singularity n) (Set.Ioo 0 1) ν

theorem early_measurable (hn : 2 ≤ n) (ν : Measure ℝ) (x : SU n) :
    AEStronglyMeasurable (fun t => density t x) (ν.restrict (Set.Ioo 0 1)) := by
  have hc : ContinuousOn (fun t => density t x) (Set.Ioo 0 1) :=
    (kernel_bounds hn).joint.comp (f := fun t => (t,x))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht.1,Set.mem_univ _⟩)
  exact hc.aestronglyMeasurable measurableSet_Ioo

theorem diagonal_test (hn : 2 ≤ n) :
    IntegrableOn (fun t => density t (1:SU n)) (Set.Ioo 0 1) ν ↔ FinitePole n ν := by
  have hp : 0 < n := by omega
  obtain ⟨A,B,hA,_,he⟩ := diagonal_bounds hn
  rw [FinitePole,IntegrableOn,IntegrableOn]
  constructor
  · intro hi
    refine (hi.div_const A).mono' (measurable_id.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < singularity n t from rpow_pos_of_pos ht.1 _),
      le_div_iff₀ hA,mul_comm]
    exact (he t ht).1
  intro hi
  refine (hi.const_mul B).mono' (early_measurable hn ν 1) ?_
  filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (density_pos hp ht.1 _)]
  exact (he t ht).2

theorem short_iff (g : SU n) (ν : Measure ℝ) :
    IntegrableOn (fun t => density t g - CommonRay.offset 1 t) (Set.Ioo 0 1) ν ↔
    IntegrableOn (fun t => density t g) (Set.Ioo 0 1) ν := by
  have he : Set.EqOn (fun t => density t g - CommonRay.offset 1 t)
      (fun t => density t g) (Set.Ioo 0 1) := by
    intro t ht
    change density t g - CommonRay.offset 1 t = density t g
    rw [CommonRay.offset,if_neg ht.2.not_ge,sub_zero]
  exact ⟨fun hi => hi.congr_fun he measurableSet_Ioo,
    fun hi => hi.congr_fun he.symm measurableSet_Ioo⟩

theorem tail_integrable (hn : 2 ≤ n) (hν : Admissible n ν) (g : SU n) :
    IntegrableOn (fun t => density t g - CommonRay.offset 1 t) (Set.Ici 1) ν := by
  obtain ⟨C,_,hc⟩ := density_decay hn
  refine ((hν.moment 1 zero_lt_one).const_mul C).restrict.mono'
    ((kernel_bounds hn).measurable hν g).restrict ?_
  filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ici] with t ht
  have hh : 1 ≤ t := ht
  rw [Real.norm_eq_abs,CommonRay.offset,if_pos hh,CommonRay.envelope,if_pos hh]
  exact hc t hh g

theorem at_pole (hn : 2 ≤ n) (hν : Admissible n ν) :
    Integrable (fun t => density t (1:SU n) - CommonRay.offset 1 t) ν ↔ FinitePole n ν := by
  rw [← diagonal_test hn,← short_iff]
  constructor
  · exact fun h => h.integrableOn
  intro hh
  have he := hh.union (tail_integrable hn hν 1)
  rw [Set.Ioo_union_Ici_eq_Ioi zero_lt_one,IntegrableOn,
    Measure.restrict_eq_self_of_ae_mem (s := Set.Ioi 0) hν.support] at he
  exact he

theorem centering_at_pole (hn : 2 ≤ n) (hi : Centering n ν ρ) :
    Integrable (fun t => density t (1:SU n) - ρ t) ν ↔ FinitePole n ν := by
  rw [← at_pole hn hi.1]
  constructor
  · intro hh
    exact (hh.sub hi.2).congr (ae_of_all _ fun t => by rw [Pi.sub_apply]; ring)
  intro hh
  exact (hh.add hi.2).congr (ae_of_all _ fun t => by rw [Pi.add_apply]; ring)

end
end HeatKernel.FirstFoot.AnalyticMix
