/-
Smoothness can be tested with squared distances to all nearby fixed points.
-/
import PolarHeat.DistanceCoordinates

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]





def actionCost (p : X × X) := dist p.1 p.2 ^ 2 / 2

theorem action_near (x : X) : ∀ᶠ p in 𝓝 (x,x),
    ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ actionCost p := by
  let C := chartAt E x
  let R := fun p : X × X => (C p.1,C p.2)
  have h := mem_chart_source E x
  have hc : ContinuousAt R (x,x) := ((C.continuousAt h).comp continuousAt_fst).prodMk
    ((C.continuousAt h).comp continuousAt_snd)
  have nn := C.open_source.mem_nhds h
  filter_upwards [prod_mem_nhds nn nn,hc.tendsto.eventually (halfSquare_smooth x)] with p hp hd
  have h₁ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C p.1 :=
    contMDiffOn_chart.contMDiffAt (C.open_source.mem_nhds hp.1)
  have h₂ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C p.2 :=
    contMDiffOn_chart.contMDiffAt (C.open_source.mem_nhds hp.2)
  have hR : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,E × E) ∞ R p :=
    (h₁.comp p contMDiffAt_fst).prodMk_space (h₂.comp p contMDiffAt_snd)
  apply ((contMDiffAt_iff_contDiffAt.mpr hd).comp p hR).congr_of_eventuallyEq
  filter_upwards [prod_mem_nhds (C.open_source.mem_nhds hp.1)
    (C.open_source.mem_nhds hp.2)] with q hq
  simp only [Function.comp_apply,R,C,halfSquare,actionCost,
    (chartAt E x).left_inv hq.1,(chartAt E x).left_inv hq.2]

variable {F H M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {J : ModelWithCorners ℝ F H}

theorem smooth_by_distance {f : M → X} {q : M} (hc : ContinuousAt f q)
    (hs : ∀ᶠ y in 𝓝 (f q),
      ContMDiffAt J 𝓘(ℝ,ℝ) ∞ (fun p => dist (f p) y ^ 2 / 2) q) :
    ContMDiffAt J 𝓘(ℝ,E) ∞ f q := by
  obtain ⟨y,L,hy,hL,hI⟩ := distance_coordinates (E := E) (f q) hs
  let C := chartAt E (f q)
  let Q : M → Fin (Module.finrank ℝ E) → ℝ := fun p i => dist (f p) (y i) ^ 2 / 2
  have hq : ContMDiffAt J 𝓘(ℝ,Fin (Module.finrank ℝ E) → ℝ) ∞ Q q :=
    contMDiffAt_pi_space.mpr hy
  have h := mem_chart_source E (f q)
  have hm : (fun i => obs (f q) (y i) (C (f q))) = Q q := by
    ext i
    simp only [obs,C,(chartAt E (f q)).left_inv h,Q]
  rw [hm] at hL
  have ht : Tendsto (C ∘ f) (𝓝 q) (𝓝 (C (f q))) := (C.continuousAt h).tendsto.comp hc
  have he : C ∘ f =ᶠ[𝓝 q] L ∘ Q := by
    filter_upwards [hc.eventually (C.open_source.mem_nhds h),ht.eventually hI] with p hp h'
    refine h'.symm.trans (congrArg L ?_)
    ext i
    change dist (C.symm (C (f p))) (y i) ^ 2 / 2 = _
    rw [C.left_inv hp]
  have hh := ((contMDiffAt_iff_contDiffAt.mpr hL).comp q hq).congr_of_eventuallyEq he
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.symm (C (f q)) :=
    contMDiffOn_chart_symm.contMDiffAt (C.open_target.mem_nhds (C.map_source h))
  apply (hi.comp q hh).congr_of_eventuallyEq
  filter_upwards [hc.eventually (C.open_source.mem_nhds h)] with p hp using (C.left_inv hp).symm

end
end PolarHeat.Riemann
