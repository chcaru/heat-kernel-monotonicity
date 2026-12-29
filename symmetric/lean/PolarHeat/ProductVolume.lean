/-
Transport the product probability through the metric product and
identify the normalization of each Gaussian.
-/
import PolarHeat.ProductRule
import PolarHeat.WalkKernel

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [MetricSpace Y] {t h s : ℝ}


lemma project_continuous (P : MetricProduct Y X) : Continuous P.e := by
  refine continuous_pi fun i => LipschitzWith.continuous (K := 1)
    (LipschitzWith.of_dist_le_mul ?_)
  intro a b
  simp only [NNReal.coe_one,one_mul]
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [P.pythagoras]
  exact single_le_sum (f := fun j => dist (P.e a j) (P.e b j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

lemma split_bump (P : MetricProduct Y X) (t : ℝ) (x y : Y) :
    bump t x y = ∏ i, bump t (P.e x i) (P.e y i) := by
  simp only [bump,P.pythagoras,← sum_neg_distrib,sum_div,Real.exp_sum]

lemma inverse_continuous [CompactSpace Y] (P : MetricProduct Y X) : Continuous P.e.symm :=
  (project_continuous P).homeoOfEquivCompactToT2.continuous_symm

variable [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, CompactSpace (X i)]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)]


def packed (P : MetricProduct Y X) (μ : ∀ i, Measure (X i)) : Measure Y :=
  Measure.map P.e.symm (Measure.pi μ)

instance packed_prob (P : MetricProduct Y X) : IsProbabilityMeasure (packed P μ) :=
  Measure.isProbabilityMeasure_map (inverse_continuous P).measurable.aemeasurable

instance packed_pos [∀ i, (μ i).IsOpenPosMeasure] (P : MetricProduct Y X) :
    (packed P μ).IsOpenPosMeasure := by
  constructor
  intro U hu hn
  rw [packed,Measure.map_apply (inverse_continuous P).measurable hu.measurableSet]
  exact (hu.preimage (inverse_continuous P)).measure_ne_zero _
    (hn.preimage P.e.symm.surjective)

theorem integral_tensor (P : MetricProduct Y X) (f : ∀ i, X i → ℝ) :
    (∫ y, ∏ i,f i (P.e y i) ∂packed P μ) = ∏ i,∫ x,f i x ∂μ i := by
  let e := (project_continuous P).homeoOfEquivCompactToT2.symm.toMeasurableEquiv
  have he : ⇑e = ⇑P.e.symm := rfl
  rw [packed,← he,integral_map_equiv,he]
  simp only [Equiv.apply_symm_apply]
  exact integral_fintype_prod_eq_prod f

lemma packed_volume (P : MetricProduct Y X) (t : ℝ) (x : Y) :
    volumeAt (packed P μ) t x = ∏ i,volumeAt (μ i) t (P.e x i) := by
  unfold volumeAt
  simp only [split_bump P]
  exact integral_tensor P (fun i => bump t (P.e x i))

lemma packed_uniform (P : MetricProduct Y X) (h : ∀ i, Uniform (μ i)) : Uniform (packed P μ) := by
  intro t ht x y
  rw [packed_volume,packed_volume]
  exact prod_congr rfl fun i _ => h i _ ht _ _

lemma packed_density (P : MetricProduct Y X) (t : ℝ) (x y : Y) :
    density (packed P μ) t x y = ∏ i,density (μ i) t (P.e x i) (P.e y i) := by
  simp only [density,split_bump P,packed_volume,prod_div_distrib]
end
end PolarHeat.Walk
