/-
Split at time one. On each side the real slice recovers the
integrand, including the subtraction at the splitting time.
-/
import AnalyticMix.Early
import AnalyticMix.Late
import AnalyticMix.Restriction
import CommonRay.Mixture
import SmallRanks.Centering

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open Metric MetricHeat MeasureTheory CommonRay

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {r t : ℝ} {ν : Measure ℝ}

theorem short_part (hn : 2 ≤ n) (h : Axes X) (hν : Admissible n ν) (hg : g ≠ 1) :
    AnalyticAt ℝ (fun x => ∫ t in Set.Ioo (0:ℝ) 1, density t (h.patch g x) -
      CommonRay.offset 1 t ∂ν) 0 := by
  have hp : 0 < n := by omega
  obtain ⟨b,hb,r,hr,C,hc⟩ := early_control hn h hg
  have ha := real_integral (F := early hp X g)
    (fun t (ht : t ∈ Set.Ioo (0:ℝ) 1) => early_smooth hp X g ht.1)
    ((early_joint hp X g).mono (fun _ h => ⟨h.1.1,h.2⟩))
    measurableSet_Ioo hr ((hν.moment b hb).const_mul C).restrict hc
  refine ha.congr (Eventually.of_forall fun x => integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with t ht
  rw [early_real hp h g ht.1,Complex.ofReal_re,CommonRay.offset,if_neg ht.2.not_ge,sub_zero]

theorem long_part (hn : 2 ≤ n) (h : Axes X) (hν : Admissible n ν) (g : SU n) :
    AnalyticAt ℝ (fun x => ∫ t in Set.Ici (1:ℝ), density t (h.patch g x) -
      CommonRay.offset 1 t ∂ν) 0 := by
  have hp : 0 < n := by omega
  obtain ⟨C,hc⟩ := late_control hn X g
  have ha := real_integral (F := late hp X g) (fun t _ => late_smooth hp X g t)
    (late_joint hn X g) measurableSet_Ici zero_lt_one
    ((hν.moment 1 zero_lt_one).const_mul C).restrict hc
  refine ha.congr (Eventually.of_forall fun x => integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ici (a := (1:ℝ)))] with t ht
  rw [late_real hn h g ht,CommonRay.offset,if_pos (Set.mem_Ici.mp ht)]

theorem patch_ne (h : Axes X) (hg : g ≠ 1) : ∀ᶠ x in 𝓝 0, h.patch g x ≠ 1 :=
  (h.patch_continuous g).continuousAt.eventually
    (isOpen_ne.mem_nhds (show h.patch g 0 ≠ 1 by rwa [h.patch_zero]))

theorem canonical (hn : 2 ≤ n) (h : Axes X) (hν : Admissible n ν) (hg : g ≠ 1) :
    AnalyticAt ℝ (fun x => mixture ν (h.patch g x)) 0 := by
  refine ((short_part hn h hν hg).add (long_part hn h hν g)).congr ?_
  filter_upwards [patch_ne h hg] with x hx
  have hi := mixture_integrable hn hν hx
  have hd : Disjoint (Set.Ioo (0:ℝ) 1) (Set.Ici 1) :=
    Set.disjoint_left.mpr fun _ ht he => ht.2.not_ge he
  have he := setIntegral_union hd measurableSet_Ici hi.integrableOn hi.integrableOn
  rw [Set.Ioo_union_Ici_eq_Ioi zero_lt_one,
    Measure.restrict_eq_self_of_ae_mem (s := Set.Ioi 0) hν.support] at he
  exact he.symm

open SmallRanks

theorem centered (hn : 2 ≤ n) (h : Axes X) {ρ : ℝ → ℝ} (hi : Centering n ν ρ) (hg : g ≠ 1) :
    AnalyticAt ℝ (fun x => renormalized ν ρ (h.patch g x)) 0 := by
  refine ((canonical hn h hi.1 hg).add (analyticAt_const
    (v := ∫ t, CommonRay.offset 1 t - ρ t ∂ν))).congr ?_
  filter_upwards [patch_ne h hg] with x hx
  exact (hi.formula hn hx).2.symm

end
end HeatKernel.FirstFoot.AnalyticMix
