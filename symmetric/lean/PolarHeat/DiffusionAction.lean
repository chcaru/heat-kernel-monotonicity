/-
The compact operator of the half-time sections realizes the classical heat action.
-/
import PolarHeat.KernelSections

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

def response (t : ℝ) (v : Lp ℝ 2 μ) : C(X,ℝ) :=
  ⟨fun x => ⟪k.signal t x,v⟫,(k.signal_cont _).inner continuous_const⟩

theorem evolved (ht : 0 < t) (f : C(X,ℝ)) (x : X) :
    k.response t (ContinuousMap.toLp 2 μ ℝ f) x = action μ K f t x := by
  change ⟪ContinuousMap.toLp 2 μ ℝ (k.sectionAt t x),_⟫ = _
  rw [integral_inner,action,if_neg ht.ne']
  simp only [k.section_apply ht]

theorem integral_formula (t : ℝ) (v : Lp ℝ 2 μ) :
    k.operator t v = ContinuousMap.toLp 2 μ ℝ
      (∫ x, ((k.response (t/2) v) x) • k.sectionAt (t/2) x ∂μ) := by
  have hc : Continuous (fun x => (k.response (t/2) v) x • k.sectionAt (t/2) x) :=
    (k.response _ _).continuous.smul (k.sections _)
  have hi := (continuous_one (k.signal_cont (t/2))).integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  rw [operator,moment,ContinuousLinearMap.integral_apply hi,← ContinuousLinearMap.integral_comp_comm _
    (hc.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _))]
  simp only [InnerProductSpace.rankOne_apply,map_smul]
  rfl

include bal in
theorem operator_apply (ht : 0 < t) (f : C(X,ℝ)) :
    k.operator t (ContinuousMap.toLp 2 μ ℝ f) =
      ContinuousMap.toLp 2 μ ℝ (k.response t (ContinuousMap.toLp 2 μ ℝ f)) := by
  let v := ContinuousMap.toLp 2 μ ℝ f
  have h := half_pos ht
  have hc : Continuous (fun x => (k.response (t/2) v) x • k.sectionAt (t/2) x) :=
    (k.response _ _).continuous.smul (k.sections _)
  rw [k.integral_formula]
  congr 1
  ext x
  rw [ContinuousMap.integral_apply (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    k.evolved ht]
  have he := congrFun (k.action_add h.le h.le f.continuous) x
  rw [add_halves] at he
  rw [he,action,if_neg h.ne']
  apply integral_congr_ae
  filter_upwards with y
  simp only [ContinuousMap.smul_apply,smul_eq_mul,k.section_apply h,v,k.evolved h,bal _ h y x,mul_comm]

end HeatKernel
end
end PolarHeat.Riemann
