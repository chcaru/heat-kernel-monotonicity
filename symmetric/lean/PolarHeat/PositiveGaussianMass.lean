/-
The limiting volume mass is strictly positive, including dimension zero.
-/
import PolarHeat.IntrinsicProbeLimit
import PolarHeat.BallVolume

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Geometry Metric Real
variable (v : ProbabilityVolume E μ)
include v

theorem probe_mass {x : X} {J : Type*} {q : Filter J} {u : J → X} {ε : J → ℝ}
    (hu : Tendsto u q (𝓝 x)) (he : Tendsto ε q (𝓝[>] 0)) :
    Tendsto (fun j => functional μ 1 (probe (halfDim E) (ε j) (u j))) q
      (𝓝 (reading E (functional μ 1) x)) :=
  (stationary v).probe_limit (positive_law (fun _ => zero_le_one)) one_pos hu he

theorem mass_pos (x : X) : 0 < reading E (functional μ 1) x := by
  obtain ⟨c,hc,h⟩ := v.lower x
  refine (mul_pos hc (exp_pos (-1/4))).trans_le ?_
  apply ge_of_tendsto (probe_mass v (x:=x) tendsto_const_nhds (tendsto_id (x:=𝓝[>] (0:ℝ))))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  have ha := sqrt_pos.mpr hs.1
  have hl := (mul_le_mul_of_nonneg_right (h _ ha (sqrt_le_one.mpr hs.2.le))
    (exp_pos _).le).trans (Walk.volume_lower (μ:=μ) ha hs.1 x)
  rw [sq_sqrt hs.1.le,show -s/(4*s) = -1/4 by field_simp [hs.1.ne'],sqrt_eq_rpow,
    ← rpow_mul_natCast hs.1.le,show (1:ℝ)/2 * Module.finrank ℝ E = halfDim E by
      unfold halfDim;ring] at hl
  rw [mean]
  change c * _ ≤ ∫ y, s^(-halfDim E) * Walk.bump s x y ∂μ
  rw [integral_const_mul,rpow_neg hs.1.le,le_inv_mul_iff₀ (rpow_pos_of_pos hs.1 _)]
  exact (le_of_eq (by ring)).trans hl

end
end PolarHeat.Riemann.Diffusion
