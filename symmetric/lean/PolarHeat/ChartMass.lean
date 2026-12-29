/-
Every point has arbitrarily small neighborhoods of positive finite volume.
-/
import PolarHeat.PositiveDensity
import PolarHeat.RawVolume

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
open Metric

namespace Volume
variable {x : X} {z : E}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

omit [IsManifold 𝓘(ℝ,E) ∞ X] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] [MeasurableSpace X] [BorelSpace X] in
lemma chart_image {U : Set E} (ht : U ⊆ (chartAt E x).target) :
    chartAt E x '' ((chartAt E x).symm '' U) = U := by
  ext z
  constructor
  · rintro ⟨_,⟨t,ht',rfl⟩,rfl⟩
    rwa [(chartAt E x).right_inv (ht ht')]
  exact fun h => ⟨_,⟨z,h,rfl⟩,(chartAt E x).right_inv (ht h)⟩

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem Raw.coord (h : Raw E μ) {U : Set E} (ho : IsOpen U) (ht : U ⊆ (chartAt E x).target) :
    μ ((chartAt E x).symm '' U) = letI := borel E
                                 letI : BorelSpace E := ⟨rfl⟩
                                 ∫⁻ t in U, ENNReal.ofReal (density E x t) := by
  have hm := ((chartAt E x).symm.isOpen_image_of_subset_source ho ht).measurableSet
  have hs : (chartAt E x).symm '' U ⊆ (chartAt E x).source :=
    (Set.image_mono ht).trans_eq (chartAt E x).symm.image_source_eq_target
  rw [h _ _ hm hs,patch_apply E hm hs,chart_image ht]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem Raw.local_mass (h : Raw E μ) (x : X) {V : Set X} (hv : V ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ V ∧ 0 < μ W ∧ μ W < ⊤ := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let e := chartAt E x
  let z := e x
  let a := density E x z
  have hs := mem_chart_source E x
  have hz := e.map_source hs
  have ha : 0 < a := at_pos hz
  have hc := at_cont hz
  have hx : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    simpa only [e.left_inv hs] using (e.symm.continuousAt hz).tendsto
  have hn : ∀ᶠ w in 𝓝 z, w ∈ e.target ∧ e.symm w ∈ V ∧ density E x w ∈ Set.Ioo (a/2) (a+1) :=
    (eventually_mem_set.mpr (e.open_target.mem_nhds hz)).and
      ((hx.eventually (eventually_mem_set.mpr hv)).and
        (hc.tendsto.eventually (eventually_mem_set.mpr (Ioo_mem_nhds (half_lt_self ha)
          (lt_add_one a)))))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hn
  have ht : ball z r ⊆ e.target := fun w hw => (hr' hw).1
  have hm := e.symm.isOpen_image_of_subset_source isOpen_ball ht
  refine ⟨e.symm '' ball z r,hm.mem_nhds ⟨z,mem_ball_self hr,e.left_inv hs⟩,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (hr' hw).2.1
  rw [h.coord isOpen_ball ht]
  constructor
  · refine lt_of_lt_of_le ?_ (setLIntegral_mono' isOpen_ball.measurableSet
      (f := fun _ => ENNReal.ofReal (a/2)) (fun w hw => ENNReal.ofReal_le_ofReal
        (hr' hw).2.2.1.le))
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos ha)).ne'
      (isOpen_ball.measure_pos volume (nonempty_ball.mpr hr)).ne'
  refine lt_of_le_of_lt (setLIntegral_mono' isOpen_ball.measurableSet
    (g := fun _ => ENNReal.ofReal (a+1)) (fun w hw => ENNReal.ofReal_le_ofReal
      (hr' hw).2.2.2.le)) ?_
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

end Volume

end
end PolarHeat.Riemann
