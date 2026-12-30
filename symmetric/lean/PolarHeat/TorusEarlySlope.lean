/-
The first nonzero projected shell determines the normalized slope at short times.
-/
import PolarHeat.TorusDirection

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable [MeasurableSpace V] [BorelSpace V]
    {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

open FlatLaw
include k

omit k in
lemma heatParameter : Tendsto (fun t : ℝ => (4*t)⁻¹) (𝓝[>] 0) atTop := by
  simp only [mul_inv]
  exact (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ) < 4⁻¹)).mpr tendsto_inv_nhdsGT_zero

theorem Canonical.first_shell (q v : V) {d : ℝ}
    (h : ∀ b < d,(distanceSeries L q v).mass b = 0) :
    Tendsto (fun t => -(2*t/gaussianScale L t) * exp (d/(4*t)) * FlatLaw.slope K q v t)
      (𝓝[>] (0:ℝ)) (𝓝 ((distanceSeries L q v).mass d)) := by
  refine (((distanceSeries L q v).asymptotic h).comp heatParameter).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [Function.comp_apply,k.distance ht,div_eq_mul_inv d]
  field_simp [(gaussianScale_pos (L := L) ht).ne',ht.ne']

theorem Canonical.short_sign (q v : V) :
    (∀ t,0 < t → FlatLaw.slope K q v t = 0) ∨
    (∀ᶠ t in 𝓝[>] 0,FlatLaw.slope K q v t < 0) ∨
    ∀ᶠ t in 𝓝[>] 0,0 < FlatLaw.slope K q v t := by
  rcases (distanceSeries L q v).sign with h|h|h
  · exact .inl fun t ht => by rw [k.distance ht,h _ (by positivity),mul_zero]
  · right;right
    filter_upwards [self_mem_nhdsWithin,heatParameter.eventually h] with t ht hh
    change 0 < t at ht
    rw [k.distance ht]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (div_pos (gaussianScale_pos ht) (by positivity))) hh
  right;left
  filter_upwards [self_mem_nhdsWithin,heatParameter.eventually h] with t ht hh
  change 0 < t at ht
  rw [k.distance ht]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos (gaussianScale_pos ht) (by positivity))) hh
end
end PolarHeat
