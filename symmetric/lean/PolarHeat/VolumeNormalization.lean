/-
Existence of normalized Riemannian volume on any nonempty compact smooth Riemannian manifold.
-/
import PolarHeat.ChartMass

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

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem Raw.locally_finite (h : Raw E μ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun x => ?_⟩
  obtain ⟨W,hW,_,_,hw⟩ := h.local_mass x (V := Set.univ) univ_mem
  exact ⟨W,hW,hw⟩

theorem Raw.positive (h : Raw E μ) (V : Set X) (ho : IsOpen V) (hv : V.Nonempty) :
    0 < μ V := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨W,_,hW,hw,_⟩ := h.local_mass x (ho.mem_nhds hx)
  exact hw.trans_le (measure_mono hW)

variable [CompactSpace X] [Nonempty X]

theorem Raw.probability (h : Raw E μ) : ProbabilityVolume E ((μ Set.univ)⁻¹ • μ) := by
  haveI := h.locally_finite
  have ht : μ Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  have hp := (h.positive Set.univ isOpen_univ Set.univ_nonempty).ne'
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let c := Measure.addHaarScalarFactor (volume : Measure E) Measure.addHaar
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hv : (volume : Measure E) = c • Measure.addHaar := Measure.isAddLeftInvariant_eq_smul _ _
  have hC : 0 < (μ Set.univ)⁻¹.toReal := ENNReal.toReal_pos
    (ENNReal.inv_ne_zero.mpr ht) (ENNReal.inv_ne_top.mpr hp)
  refine ⟨⟨?_⟩,⟨(μ Set.univ)⁻¹.toReal * c,by positivity,?_⟩⟩
  · rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hp ht]
  intro x U ho hU
  rw [Measure.smul_apply,smul_eq_mul,h.coord ho hU,hv,Measure.restrict_smul,
    lintegral_smul_measure,ENNReal.smul_def,smul_eq_mul]
  simp only [ENNReal.ofReal_mul (mul_pos hC (show (0:ℝ) < c by positivity)).le,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp),ENNReal.ofReal_coe_nnreal,mul_assoc]

variable [IsRiemannianManifold 𝓘(ℝ,E) X] (E X)

theorem probability_exists : ∃ μ : Measure X, ProbabilityVolume E μ := by
  obtain ⟨μ,hμ⟩ := raw_exists E X
  exact ⟨_,hμ.probability⟩

end Volume

end
end PolarHeat.Riemann
