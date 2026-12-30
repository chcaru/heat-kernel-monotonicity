/-
An isometry between open sets is smooth in squared-distance coordinates.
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

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

set_option maxHeartbeats 480000 in
/-- Local distance coordinates are enough for isometric covering maps. -/
theorem smooth_local (e : OpenPartialHomeomorph X Y) (hx : x ∈ e.source)
    (hd : ∀ᶠ w in 𝓝 x, ∀ᶠ z in 𝓝 x, dist (e z) (e w) = dist z w) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ e x := by
  let a := chartAt E x
  let b := chartAt F (e x)
  let P := b ∘ e ∘ a.symm
  have he : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have h := (e.symm.continuousAt (e.map_source hx)).tendsto
    rwa [e.left_inv hx] at h
  have h0 := mem_chart_source E x
  have h1 := mem_chart_source F (e x)
  obtain ⟨y,L,hy,hL,hI⟩ := distance_coordinates (E := F) (e x)
    (inter_mem (e.open_target.mem_nhds (e.map_source hx))
      (he.eventually ((obs_smooth (E := E) x).and hd)))
  have ha : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
    have h := (a.symm.continuousAt (a.map_source h0)).tendsto
    rwa [a.left_inv h0] at h
  have hc := (e.continuousAt hx).tendsto.comp ha
  have hb := (b.continuousAt h1).tendsto.comp hc
  let Q := fun z : E => fun i => obs x (e.symm (y i)) z
  have hq : ContDiffAt ℝ ∞ Q (a x) := contDiffAt_pi.mpr fun i => (hy i).2.1
  have hd' : ∀ᶠ z in 𝓝 x, ∀ i, dist (e z) (y i) = dist z (e.symm (y i)) := by
    apply eventually_all.mpr
    intro i
    simpa only [e.right_inv (hy i).1] using (hy i).2.2
  have hq0 : Q (a x) = fun i => obs (e x) (y i) (b (e x)) := by
    ext i
    simp only [Q,obs,a,b,(chartAt E x).left_inv h0,(chartAt F (e x)).left_inv h1,hd'.self_of_nhds]
  have hp : ContDiffAt ℝ ∞ P (a x) := by
    rw [← hq0] at hL
    apply (hL.comp (a x) hq).congr_of_eventuallyEq
    filter_upwards [hb.eventually hI,hc.eventually (b.open_source.mem_nhds h1),
      ha.eventually hd'] with z hz hm hd
    refine Eq.trans hz.symm (congrArg L ?_)
    ext i
    change dist (b.symm (b (e (a.symm z)))) (y i) ^ 2 / 2 =
      dist (a.symm z) (e.symm (y i)) ^ 2 / 2
    change e (a.symm z) ∈ b.source at hm
    rw [b.left_inv hm,hd i]
  exact contMDiffAt_iff.mpr ⟨e.continuousAt hx,hp.contDiffWithinAt⟩

end
end PolarHeat.Riemann
