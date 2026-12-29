/-
Fourier probability measure is Riemannian probability volume in the lifted atlas.
-/
import PolarHeat.TorusCell
import PolarHeat.TorusGram

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Torus
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} [DiscreteTopology L]


open Module FlatLaw Harmonic
open scoped ENNReal Pointwise

variable [FiniteDimensional ℝ E] {n : ℕ} (b : Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (Flat (periods b))] [BorelSpace (Flat (periods b))]


theorem injective_measure {U : Set E} (ho : IsOpen U) (hi : Set.InjOn (proj (periods b)) U) :
    law b (proj (periods b) '' U) = (PolarHeat.density b : ℝ≥0∞) * volume U := by
  have hm := ((projection (periods b)).isLocalHomeomorph.isOpenMap U ho).measurableSet
  rw [preimage_measure b hm,regionLaw,Measure.smul_apply,
    Measure.restrict_apply (hm.preimage (projection (periods b)).continuous.measurable),
    injective_cell b ho.measurableSet hi]
  rfl

variable [ChartedSpace E (Flat (periods b))] [IsManifold 𝓘(ℝ,E) ∞ (Flat (periods b))]

omit [MeasurableSpace E] [BorelSpace E] in
theorem volume_law (h : Atlas (periods b)) :
    letI := h.tensor
    ProbabilityVolume E (law b) := by
  letI := h.tensor
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let c := Measure.addHaarScalarFactor (volume : Measure E) Measure.addHaar
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hd := density_pos b
  refine ⟨prob b,⟨(PolarHeat.density b : ℝ) * c,by positivity,?_⟩⟩
  intro x U ho ht
  let e := chartAt E x
  have he : Set.EqOn e.symm (proj (periods b)) U :=
    (h e (chart_mem_atlas E x)).mono ht
  have hi := (e.symm.injOn.mono ht).congr he
  rw [he.image_eq,injective_measure b ho hi]
  have hdens : ∀ᵐ z ∂(Measure.addHaar.restrict U), density E x z = 1 :=
    (ae_restrict_mem ho.measurableSet).mono fun _ hz => h.chart_density x (ht hz)
  have hvol : (volume : Measure E) = c • Measure.addHaar :=
    Measure.isAddLeftInvariant_eq_smul _ _
  rw [hvol,Measure.smul_apply]
  rw [lintegral_congr_ae (hdens.mono (fun z hz => congrArg
    (fun a => ENNReal.ofReal ((PolarHeat.density b : ℝ) * c * a)) hz))]
  rw [mul_one,lintegral_const,Measure.restrict_apply_univ,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_coe_nnreal,mul_assoc]
  rfl

end
end PolarHeat.Riemann.Torus
