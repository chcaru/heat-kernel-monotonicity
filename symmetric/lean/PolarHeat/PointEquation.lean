/-
Pointwise heat equation for each column of the classical kernel at positive time.
-/
import PolarHeat.HeatTrial
import PolarHeat.ClassicalSemigroup

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    {s b : ℝ} {x : X} {ε : ℝ}

variable [BorelSpace X]

namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

theorem shifted (hs : 0 < s) (y : X) : Solution E (fun t x => K (t+s) x y) := by
  let F := action μ K (fun x => K s x y)
  have hF : Solution E F := k.solves _ (k.column hs y)
  have he (r : ℝ) (hr : 0 ≤ r) : F r = (fun x => K (r+s) x y) := by
    funext x
    rcases hr.eq_or_lt with rfl|hp
    · simp [F,action]
    rw [law k hp hs]
    simp [F,action,hp.ne']
  refine ⟨hF.continuous.congr (fun z hz => (congrFun (he z.1 hz.1) z.2).symm),?_,?_⟩
  · intro r hr
    rw [← he r hr.le]
    exact hF.twice r hr
  intro r hr x
  rw [← he r hr.le]
  exact (hF.equation r hr x).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds hr] with a ha using (congrFun (he a ha.le) x).symm)

/-- Classical heat equation for a point source at strictly positive time. -/
theorem trial (y : X) : Trial E (fun t x => K t x y) 0 where
  continuous := by
    rintro ⟨r,x⟩ ⟨hr,_⟩
    have hp := half_pos (show 0 < r from hr)
    have hm : Set.Ici (0:ℝ) ×ˢ (Set.univ : Set X) ∈ 𝓝 (r-r/2,x) :=
      prod_mem_nhds (Ici_mem_nhds (sub_pos.mpr (half_lt_self hr))) Filter.univ_mem
    have hc : ContinuousAt (fun z : ℝ × X => (z.1-r/2,z.2)) (r,x) := by fun_prop
    have hd := ((k.shifted hp y).continuous.continuousAt hm).comp (f := fun z : ℝ × X =>
      (z.1-r/2,z.2)) hc
    simpa only [Function.comp_def,Function.uncurry,sub_add_cancel] using!
      hd.continuousWithinAt (s := Set.Ioi (0:ℝ) ×ˢ (Set.univ : Set X))
  residual := continuousOn_const
  twice r hr := by
    have hh := (k.shifted (half_pos hr) y).twice _ (half_pos hr)
    rw [add_halves] at hh
    exact hh
  equation r hr x := by
    have he := (k.shifted (half_pos hr) y).equation _ (half_pos hr) x
    have h := he.comp_of_eq r ((hasDerivAt_id' r).sub_const (r/2)) (by ring)
    simpa only [Function.comp_def,sub_add_cancel,add_halves,mul_one,Pi.zero_apply,add_zero]
      using! h

end HeatKernel
end
end PolarHeat.Riemann
