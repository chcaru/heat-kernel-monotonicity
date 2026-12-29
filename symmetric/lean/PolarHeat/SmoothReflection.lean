/-
Initial velocity reversal gives a smooth formula for the varying point symmetry on a diagonal neighborhood.
-/
import PolarHeat.ReflectedVelocity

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


namespace Reflection

open Change Join
variable {e : X ≃ᵢ X} {a b : X}

variable (A : Reflections E X) [CompactSpace X]

def mirror (U : E × E → C(I,E × E)) (L : E × E → E × E) (z : E × E) : E :=
  (endpoints U ((L z).1,-(L z).2)).2

omit [FiniteDimensional ℝ E] in
lemma mirror_smooth {g : E → Form E} {u : E} (H : Geometry.Normal g u U L) :
    ∀ᶠ p in 𝓝 (u,u), ContDiffAt ℝ ∞ (mirror U L) p := by
  let Q := fun z => ((L z).1,-(L z).2)
  have ht : Tendsto Q (𝓝 (u,u)) (𝓝 (u,0)) := by
    simpa only [Q,neg_zero] using (H.small.fst_nhds.prodMk_nhds H.small.snd_nhds.neg)
  filter_upwards [H.smooth,ht.eventually H.family.smooth] with p hp h
  exact ((endpoints_smooth h).comp p (hp.fst.prodMk hp.snd.neg)).snd

theorem formula (H : Geometry.Normal (chartForm x) (chartAt E x x) U L) :
    (fun p : X × X => A.s p.1 p.2) =ᶠ[𝓝 (x,x)]
      fun p => (chartAt E x).symm (mirror U L (chartAt E x p.1,chartAt E x p.2)) := by
  have ht : Tendsto (fun p : X × X => (p.1,A.s p.1 p.2)) (𝓝 (x,x)) (𝓝 (x,x)) := by
    have h := (continuousAt_fst (p := (x,x))).prodMk_nhds (joint A x x)
    simpa only [(A.point x).1] using h
  filter_upwards [velocity A H,ht.eventually (obs_near H)] with p hv hs
  dsimp only [mirror]
  dsimp only at hv hs
  rw [← hv,hs.2.2.2.1,hs.2.1]

theorem near_smooth (x : X) : ∀ᶠ p in 𝓝 (x,x),
    ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (fun p : X × X => A.s p.1 p.2) p := by
  obtain ⟨U,L,H⟩ := metric_normal (E := E) x
  let C := chartAt E x
  let R := fun p : X × X => (C p.1,C p.2)
  let a := C x
  have h := mem_chart_source E x
  have hc : ContinuousAt R (x,x) := ((C.continuousAt h).comp continuousAt_fst).prodMk
    ((C.continuousAt h).comp continuousAt_snd)
  have hm := mirror_smooth H
  have hu : mirror U L (a,a) = a := by
    dsimp only [mirror,a,C]
    rw [H.base,neg_zero,H.family.at_rest]
  have ht : Tendsto (fun p => mirror U L (R p)) (𝓝 (x,x)) (𝓝 a) := by
    have ht' := hm.self_of_nhds.continuousAt.tendsto
    rw [hu] at ht'
    exact ht'.comp hc
  have nn := C.open_source.mem_nhds h
  filter_upwards [(formula A H).eventuallyEq_nhds,prod_mem_nhds nn nn,
    hc.tendsto.eventually hm,ht.eventually (C.open_target.mem_nhds (C.map_source h))]
    with p he hp hd ht'
  have h₁ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C p.1 :=
    contMDiffOn_chart.contMDiffAt (C.open_source.mem_nhds hp.1)
  have h₂ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C p.2 :=
    contMDiffOn_chart.contMDiffAt (C.open_source.mem_nhds hp.2)
  have h₃ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.symm (mirror U L (R p)) :=
    contMDiffOn_chart_symm.contMDiffAt (C.open_target.mem_nhds ht')
  have hR : ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,E × E) ∞ R p :=
    (h₁.comp p contMDiffAt_fst).prodMk_space (h₂.comp p contMDiffAt_snd)
  exact (h₃.comp (f := mirror U L ∘ R) p
    ((contMDiffAt_iff_contDiffAt.mpr hd).comp p hR)).congr_of_eventuallyEq he

end Reflection

end
end PolarHeat.Riemann
