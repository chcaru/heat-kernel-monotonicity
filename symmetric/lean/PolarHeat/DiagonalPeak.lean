/-
The point-source limit separates evaluation vectors and makes the heat diagonal a strict peak.
-/
import PolarHeat.SpectralMotion
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {t u : ℝ} {x v w : V} {z : ℝ × V}

open MeasureTheory

variable {X : Type*} {K : ℝ → X → X → ℝ}
    {E : ι → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    {D : Resolution K E}

variable [MetricSpace X] [MeasurableSpace X] {μ : Measure X} {a b : X}

def PointSource (μ : Measure X) (K : ℝ → X → X → ℝ) : Prop :=
  ∀ x, ∀ g : X → ℝ, Continuous g →
    Tendsto (fun t => ∫ y, K t x y * g y ∂μ) (𝓝[>] 0) (𝓝 (g x))

lemma PointSource.separates (p : PointSource μ K) (D : Resolution K E)
    (h : a ≠ b) : ∃ i, D.ev i a ≠ D.ev i b := by
  by_contra! he
  have hk (t : ℝ) (ht : 0 < t) : K t a = K t b := by
    funext y
    rw [← (D.expansion t ht a y).tsum_eq,← (D.expansion t ht b y).tsum_eq]
    exact tsum_congr fun i => by rw [he i]
  have hl := p a (dist a) (continuous_const.dist continuous_id)
  have hr := p b (dist a) (continuous_const.dist continuous_id)
  have eq : dist a a = dist a b := by
    refine tendsto_nhds_unique_of_eventuallyEq hl hr ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hk t ht]
  exact h (dist_eq_zero.mp (eq.symm.trans (dist_self _)))

lemma complex_diag {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (u : F) :
    (inner ℂ u u).re = ‖u‖ ^ 2 := by
  have hh : inner ℂ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  rw [hh,Complex.ofReal_re]

theorem PointSource.peak (p : PointSource μ K) (D : Resolution K E)
    (ht : 0 < t) (he : K t b b = K t a a) (h : a ≠ b) : K t a b < K t a a := by
  obtain ⟨i,hi⟩ := p.separates D h
  have hs : HasSum (fun j => ‖D.ev j a - D.ev j b‖ ^ 2 * exp (-D.rate j * t))
      (K t a a - 2 * K t a b + K t b b) := by
    refine (((D.expansion t ht a a).sub ((D.expansion t ht a b).mul_left 2)).add
      (D.expansion t ht b b)).congr_fun ?_
    intro j
    rw [complex_diag,complex_diag,norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex]
    ring
  have hp := hs.summable.tsum_pos (fun _ => mul_nonneg (sq_nonneg _) (exp_pos _).le) i
    (mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi))) (exp_pos _))
  rw [hs.tsum_eq,he] at hp
  linarith
end
end PolarHeat
