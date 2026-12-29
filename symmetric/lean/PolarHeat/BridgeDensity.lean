/-
The bridge density and signed integrand for the scaled spatial
derivative. The normalizing factor is positive and cancels exactly.
-/
import PolarHeat.Semigroup

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Bridge
noncomputable section

open MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

variable [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ]
    {k : ℝ → X → X → ℝ} {a : X} {c : ℝ → X} {σ : ℝ → ℝ} {t : ℝ}

def scale (σ : ℝ → ℝ) (e t : ℝ) := σ t * exp (e / (2*t))

def mass (k : ℝ → X → X → ℝ) (σ : ℝ → ℝ) (a x : X) (t : ℝ) (b : X) :=
  scale σ (energy a x) t * (k (t/2) a b * k (t/2) b x)

def flux (k : ℝ → X → X → ℝ) (σ : ℝ → ℝ) (a : X) (c : ℝ → X) (t : ℝ) (b : X) :=
  scale σ (energy a (c 0)) t * (k (t/2) a b * (2*t * velocity k c (t/2) b))

variable (h : Semigroup μ k c)
include h

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma Semigroup.mass_pos (ht : 0 < t) (hs : 0 < σ t) (a x b : X) :
    0 < mass k σ a x t b :=
  mul_pos (mul_pos hs (exp_pos _)) (mul_pos (h.pos _ (half_pos ht) _ _) (h.pos _ (half_pos ht) _ _))

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma Semigroup.ratio (ht : 0 < t) (hs : 0 < σ t) (a b : X) :
    flux k σ a c t b / mass k σ a (c 0) t b =
      (2*t * velocity k c (t/2) b) / k (t/2) b (c 0) := by
  rw [mass,flux,scale,mul_div_mul_left _ _ (mul_pos hs (exp_pos _)).ne',
    mul_div_mul_left _ _ (h.pos _ (half_pos ht) _ _).ne']

lemma Semigroup.mass_integrable (ht : 0 < t) (σ : ℝ → ℝ) (a x : X) :
    Integrable (mass k σ a x t) μ :=
  Continuous.integrable_of_hasCompactSupport
    (continuous_const.mul ((h.left _ (half_pos ht) a).mul (h.right _ (half_pos ht) x)))
    (HasCompactSupport.of_compactSpace _)

lemma Semigroup.flux_integrable (ht : 0 < t) (σ : ℝ → ℝ) (a : X) :
    Integrable (flux k σ a c t) μ := by
  have hv : Continuous (velocity k c (t/2)) :=
    (h.joint _ (half_pos ht)).comp (continuous_const.prodMk continuous_id)
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact continuous_const.mul ((h.left _ (half_pos ht) a).mul (continuous_const.mul hv))

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma Semigroup.integral_mass (ht : 0 < t) (σ : ℝ → ℝ) (a x : X) :
    ∫ b, mass k σ a x t b ∂μ = scale σ (energy a x) t * k t a x := by
  rw [h.step t ht a x]
  exact integral_const_mul _ _

lemma Semigroup.integral_flux (ht : 0 < t) (σ : ℝ → ℝ) (a : X) :
    ∫ b, flux k σ a c t b ∂μ = scale σ (energy a (c 0)) t * (2*t * velocity k c t a) := by
  unfold flux
  rw [integral_const_mul, h.endpoint_deriv ht, ← integral_const_mul (2*t)]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun b => by ring
end
end PolarHeat.Bridge
