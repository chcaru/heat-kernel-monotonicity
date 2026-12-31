/-
Right continuity at zero on the open chamber, using the compact closed simplex as a bound.
-/
import PolarHeat.InitialEnergyDensity

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

open Harmonic Ordered Stratum
variable {k : ℕ} {f : V → ℝ} {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}
    {c : Coordinates k V}

variable [FiniteDimensional ℝ V]

variable {U : PDE.Field V} {G : ℝ → V → ℝ}

variable [MeasurableSpace V] [BorelSpace V]

theorem Components.start (h : Components c G) (R : κ → Factor V) (n : κ → ℕ) :
    Tendsto (fun t => energy c R n (G t)) (𝓝[>] 0) (𝓝 (energy c R n (G 0))) := by
  let F := fun z : ℝ × V => jac R n z.2 * density c (G z.1) z.2
  have hF : ContinuousOn F {z | 0 ≤ z.1} := h.integrand R n
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (cell_compact c)
    ).exists_bound_of_continuousOn (hF.mono (fun _ hz => hz.1.1))
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (cell c)) (F := fun t x => F (t,x)) (fun _ => B) ?_ ?_
    (cell_integrable c continuous_const) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h.at_time R n (Set.mem_Ioi.mp ht).le).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    filter_upwards [ae_restrict_mem (cell_open c).measurableSet] with x hx
    exact hB (t,x) ⟨⟨ht.1.le,ht.2⟩,cell_sub c hx⟩
  · refine ae_of_all _ fun x => ?_
    have ht : Tendsto (fun t => (t,x)) (𝓝[>] (0:ℝ)) (𝓝[{z : ℝ × V | 0 ≤ z.1}] (0,x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.prodMk_nhds tendsto_const_nhds),by
        filter_upwards [self_mem_nhdsWithin] with t h using (Set.mem_Ioi.mp h).le⟩
    exact (hF (0,x) (show (0:ℝ) ≤ 0 from le_rfl)).tendsto.comp ht
end
end PolarHeat.Chamber
