/-
In a prescribed neighborhood of the central point, any sufficiently close pair of endpoints has a minimizing spray trajectory.
-/
import PolarHeat.SprayMinimizing
import PolarHeat.DetectedSegments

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

namespace Affine
open Metric
variable {γ : ℝ → X} {d t : ℝ}

theorem arc_near (H : Geometry.Normal (chartForm x) (chartAt E x x) U L)
    {V : Set X} (hV : V ∈ 𝓝 x) :
    ∀ᶠ p : X × X in 𝓝 (x,x), ∃ f : ℝ → E × E, solves (chartForm x) f ∧
      Set.MapsTo (fun t => (f t).1) I (chartAt E x).target ∧
      let η := fun t => (chartAt E x).symm (f t).1
      Segment η ∧ Set.MapsTo η I V ∧ η 0 = p.1 ∧ η 1 = p.2 := by
  let e := chartAt E x
  have hx := mem_chart_source E x
  have hc := e.continuousAt hx
  have hv : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.symm.continuousAt (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
  have ht : Tendsto (fun p : X × X => (e p.1,e p.2)) (𝓝 (x,x)) (𝓝 (e x,e x)) :=
    (hc.comp continuousAt_fst).prodMk_nhds (hc.comp continuousAt_snd)
  obtain ⟨δ,hd,h⟩ := small_segment H
  filter_upwards [ht.eventually H.endpoints_eq,(H.small.comp ht).eventually
    (H.family.solves_near hd),(H.small.comp ht).eventually (H.family.inside hv),
    prod_mem_nhds (e.open_source.mem_nhds hx) (e.open_source.mem_nhds hx)]
    with p he hs hy hm
  let q := L (e p.1,e p.2)
  refine ⟨U q ∘ clamp,hs.2.1,fun _ hu => (hy hu).1,h _ hs.2.1 hs.2.2,
    fun _ hu => (hy hu).2,?_,?_⟩
  · change e.symm (((U q) ∘ clamp) 0).1 = p.1
    rw [show (U q ∘ clamp) 0 = q from hs.1,show q.1 = e p.1 from congrArg Prod.fst he]
    exact e.left_inv hm.1
  change e.symm (((U q) ∘ clamp) 1).1 = p.2
  rw [Function.comp_apply,show clamp 1 = 1 from clamp_val 1,
    show (U q 1).1 = e p.2 from congrArg Prod.snd he]
  exact e.left_inv hm.2

end Affine

end
end PolarHeat.Riemann
