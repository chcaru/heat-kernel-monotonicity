/-
Centered derivatives of periodic Lipschitz functions have integral zero.
-/
import PolarHeat.CenterControl

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

open MeasureTheory Module

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V} {f g : V → ℝ}
namespace Average

variable (b : Average L μ K) [IsProbabilityMeasure μ]


include b

theorem slope (hf : Limited f) (hp : Periodic L f) (h : ∀ x, Centered f x v (g x)) :
    Integrable g μ ∧ (∫ x,g x ∂μ) = 0 := by
  let F := fun t : ℝ => fun x => centered f x v t
  have hc (t : ℝ) : Continuous (F t) := by
    have := hf.1
    unfold F centered; fun_prop
  obtain ⟨C,hC⟩ := hf.bound b.compact v
  refine ⟨Integrable.of_bound ?_ C ?_,?_⟩
  · exact (measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ)) (fun t => (hc t).measurable)
      (tendsto_pi_nhds.mpr h)).aestronglyMeasurable
  · exact b.carries.mono fun x hx => le_of_tendsto (Tendsto.norm (h x))
      (hC.mono fun _ hw => hw x hx)
  have he (t : ℝ) : (∫ x,F t x ∂μ) = 0 := by
    have ha (a : V) : Integrable (fun x => f (x+a)) μ :=
      b.integrable (hf.1.comp (continuous_id.add continuous_const))
    unfold F centered
    rw [integral_div,integral_sub (ha _) (ha _),b.shift _ hf.1 hp,b.shift _ hf.1 hp,sub_self,zero_div]
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := 𝓝[>] (0:ℝ)) (F := F) (f := g) (fun _ => C)
    (Eventually.of_forall fun t => (hc t).aestronglyMeasurable)
    (hC.mono fun t h₁ => b.carries.mono (fun x => h₁ x)) (integrable_const _)
    (Eventually.of_forall h)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (Eventually.of_forall fun t => (he t).symm))

end Average
end
end PolarHeat.Harmonic
