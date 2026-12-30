/-
Lift the heat law to the Hilbert space. A fixed positive time gives a continuous starting value.
-/
import PolarHeat.DiffusionAction
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t u : ℝ} {x y : X}

namespace HeatKernel
variable (k : HeatKernel E μ K)

open Representation
variable [IsProbabilityMeasure μ] {s : ℝ}
    (bal : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)

include bal

theorem operator_add (ht : 0 < t) (hs : 0 < s) (v : Lp ℝ 2 μ) :
    k.operator (t+s) v = k.operator t (k.operator s v) := by
  have hd := ContinuousMap.toLp_denseRange ℝ μ (p := 2) ℝ (by simp)
  refine hd.induction_on (p := fun w => k.operator (t+s) w = k.operator t (k.operator s w)) v (isClosed_eq (k.operator _).continuous
    ((k.operator _).continuous.comp (k.operator _).continuous)) ?_
  intro f
  rw [k.operator_apply bal (add_pos ht hs),k.operator_apply bal hs,k.operator_apply bal ht]
  congr 1
  ext x
  rw [k.evolved ht,k.evolved (add_pos ht hs),k.action_add ht.le hs.le f.continuous]
  have he : ⇑(k.response s (ContinuousMap.toLp 2 μ ℝ f)) = action μ K f s :=
    funext (k.evolved hs f)
  rw [he]

theorem continuous_evolution (f : C(X,ℝ)) :
    ContinuousOn (fun t => k.operator t (ContinuousMap.toLp 2 μ ℝ f)) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_restrict]
  let v := ContinuousMap.toLp 2 μ ℝ f
  have hu : Continuous (fun z : Set.Ioi (0:ℝ) × X => action μ K f z.1 z.2) :=
    (k.solves f f.continuous).continuous.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun z => ⟨(Set.mem_Ioi.mp z.1.property).le,Set.mem_univ _⟩)
  have hv : Continuous (fun t : Set.Ioi (0:ℝ) => k.response t v) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact hu.congr fun z => (k.evolved z.1.property f _).symm
  exact ((ContinuousMap.toLp 2 μ ℝ).continuous.comp hv).congr
    (fun t => (k.operator_apply bal t.property f).symm)

theorem strong (v : Lp ℝ 2 μ) : ContinuousOn (fun t => k.operator t v) (Set.Ioi 0) := by
  intro t ht
  obtain ⟨e,he,hte⟩ := exists_between (Set.mem_Ioi.mp ht)
  obtain ⟨f,hf⟩ : ∃ f : C(X,ℝ), k.operator e v = ContinuousMap.toLp 2 μ ℝ f :=
    ⟨_,k.integral_formula e v⟩
  have hc := (k.continuous_evolution bal f).continuousAt
    (isOpen_Ioi.mem_nhds (sub_pos.mpr hte))
  apply ContinuousAt.continuousWithinAt
  refine (hc.comp (f := fun s => s-e) (continuousAt_id.sub continuousAt_const)).congr ?_
  filter_upwards [lt_mem_nhds hte] with u hu
  dsimp
  rw [← hf,← k.operator_add bal (sub_pos.mpr hu) he,sub_add_cancel]

end HeatKernel
end
end PolarHeat.Riemann
