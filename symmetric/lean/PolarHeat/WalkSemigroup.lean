/-
Apply the ordinary heat semigroup to a continuous test. Starting
at time zero uses the identity operator.
-/
import PolarHeat.WalkError

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h s t ε C : ℝ} {a b : X} {f g : X → ℝ} {K F : ℝ → X → X → ℝ}


structure Kernel (μ : Measure X) (K : ℝ → X → X → ℝ) : Prop where
  pos : ∀ t, 0 < t → ∀ x y, 0 < K t x y
  joint : ∀ t, 0 < t → Continuous (Function.uncurry (K t))
  unit : ∀ t, 0 < t → ∀ x, ∫ y,K t x y ∂μ = 1
  law : ∀ h, 0 < h → ∀ s, 0 < s → ∀ x y,
    K (h+s) x y = ∫ z, K h x z * K s z y ∂μ

def propagate (μ : Measure X) (K : ℝ → X → X → ℝ) (s : ℝ) (f : X → ℝ) (x : X) :=
  if s = 0 then f x else act μ (K s x) f

lemma Row.average (k : Row μ f) (hg : Continuous g) (hb : ∀ y, |g y| ≤ C) :
    |act μ f g| ≤ C := by
  rw [act,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, f x * C ∂μ := by
      apply integral_mono (k.int_mul hg).norm ((int k.regular μ).mul_const _)
      intro x
      change ‖f x*g x‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (k.pos _)]
      exact mul_le_mul_of_nonneg_left (hb _) (k.pos _)
    _ = _ := by rw [integral_mul_const,k.unit,one_mul]

namespace Kernel
variable (p : Kernel μ K)
include p

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma row (ht : 0 < t) (x : X) : Row μ (K t x) :=
  ⟨(p.joint _ ht).comp (continuous_const.prodMk continuous_id),fun y => (p.pos _ ht x y).le,
    p.unit _ ht x⟩

lemma bound (hs : 0 ≤ s) (hf : Continuous f) (hb : ∀ y, |f y| ≤ C) (x : X) :
    |propagate μ K s f x| ≤ C := by
  rcases hs.eq_or_lt with e|e
  · simp [propagate,← e,hb _]
  rw [propagate,if_neg e.ne']
  exact (p.row e x).average hf hb

lemma cont (hs : 0 ≤ s) (hf : Continuous f) : Continuous (propagate μ K s f) := by
  rcases hs.eq_or_lt with e|e
  · unfold propagate;simpa [← e] using! hf
  have hg : Continuous (Function.uncurry fun x y => K s x y * f y) :=
    (p.joint s e).mul (hf.comp continuous_snd)
  unfold propagate
  simp only [if_neg e.ne',act]
  simpa only [setIntegral_univ] using! continuous_parametric_integral_of_continuous (μ := μ)
    hg isCompact_univ

lemma add (hh : 0 < h) (hs : 0 ≤ s) (hf : Continuous f) (x : X) :
    propagate μ K (h+s) f x = act μ (K h x) (propagate μ K s f) := by
  rcases hs.eq_or_lt with e|e
  · simp [propagate,← e,hh.ne',act]
  have hc : Continuous (Function.uncurry fun y z => K h x z * K s z y * f y) :=
    (((p.row hh x).regular.comp continuous_snd).mul ((p.joint _ e).comp continuous_swap)).mul
      (hf.comp continuous_fst)
  simp only [propagate,if_neg e.ne',if_neg (add_pos hh e).ne',act,p.law h hh s e,
    ← integral_mul_const,← integral_const_mul]
  simpa only [mul_assoc] using integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := μ) hc
    (HasCompactSupport.of_compactSpace _)

end Kernel
end
end PolarHeat.Walk
