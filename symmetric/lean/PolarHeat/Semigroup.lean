/-
Differentiate the midpoint integral on a compact probability
space. Only the ordinary semigroup property is an input here.
-/
import PolarHeat.Hinged
import Mathlib.Analysis.Calculus.ParametricIntegral

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Bridge
noncomputable section

open MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

variable [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ]
    {k : ℝ → X → X → ℝ} {a : X} {c : ℝ → X} {σ : ℝ → ℝ} {t : ℝ}

def velocity (k : ℝ → X → X → ℝ) (c : ℝ → X) (t : ℝ) (a : X) :=
  deriv (fun s => k t a (c s)) 0

structure Semigroup (μ : Measure X) (k : ℝ → X → X → ℝ) (c : ℝ → X) : Prop where
  pos : ∀ t, 0 < t → ∀ x y, 0 < k t x y
  left : ∀ t, 0 < t → ∀ x, Continuous (k t x)
  right : ∀ t, 0 < t → ∀ y, Continuous (fun x => k t x y)
  diff : ∀ t, 0 < t → ∀ x, Differentiable ℝ (fun s => k t x (c s))
  joint : ∀ t, 0 < t →
    Continuous (fun p : ℝ × X => deriv (fun s => k t p.2 (c s)) p.1)
  step : ∀ t, 0 < t → ∀ x y, k t x y = ∫ b, k (t/2) x b * k (t/2) b y ∂μ

lemma integral_deriv {f g : ℝ → X → ℝ} (hf : ∀ s, Continuous (f s))
    (hg : Continuous (Function.uncurry g))
    (hd : ∀ s y, HasDerivAt (fun t => f t y) (g s y) s) :
    HasDerivAt (fun t => ∫ y, f t y ∂μ) (∫ y, g 0 y ∂μ) 0 := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod isCompact_univ
    |>.exists_bound_of_continuousOn hg.continuousOn
  have he : Continuous (g 0) := hg.comp (continuous_const.prodMk continuous_id)
  have hs : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) one_pos
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g) (μ := μ)
    (bound := fun _ => C) hs (Eventually.of_forall fun t => (hf t).aestronglyMeasurable)
    ((hf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    he.aestronglyMeasurable (Eventually.of_forall fun b s h => hC (s,b) ⟨h,Set.mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun b s _ => hd s b)).2

lemma Semigroup.endpoint_deriv (h : Semigroup μ k c) (ht : 0 < t) (a : X) :
    velocity k c t a = ∫ b, k (t/2) a b * velocity k c (t/2) b ∂μ := by
  let f (s : ℝ) (b : X) := k (t/2) a b * k (t/2) b (c s)
  let g (s : ℝ) (b : X) := k (t/2) a b * deriv (fun u => k (t/2) b (c u)) s
  have hp := half_pos ht
  have hh := integral_deriv (μ := μ) (f := f) (g := g)
    (fun s => (h.left _ hp a).mul (h.right _ hp (c s)))
    (((h.left _ hp a).comp continuous_snd).mul (h.joint _ hp))
    (fun s y => ((h.diff _ hp y s).hasDerivAt.const_mul _))
  have he : (fun s => k t a (c s)) = fun s => ∫ b, f s b ∂μ := funext fun s => h.step t ht a (c s)
  exact (h.diff _ ht a 0).hasDerivAt.unique (by rw [he]; exact hh)
end
end PolarHeat.Bridge
