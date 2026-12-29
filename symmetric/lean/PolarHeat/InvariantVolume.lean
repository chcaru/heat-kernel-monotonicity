/-
Uniqueness of probability volume with center-independent Gaussian
mass, via an approximate identity. No group averaging is necessary.
-/
import PolarHeat.WalkTail

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h s t ε C : ℝ} {a b : X} {f g : X → ℝ} {K F : ℝ → X → X → ℝ}


lemma Uniform.same (u : Uniform μ) (v : Uniform ν) (ht : 0 < t) (x y : X) :
    volumeAt μ t x = volumeAt ν t y := by
  have he := integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := ν)
    (continuous_bump (X := X) t) (HasCompactSupport.of_compactSpace _)
  have hμ (a : X) : (∫ b,bump t b a ∂μ) = volumeAt μ t x := by
    rw [u _ ht x a,volumeAt]
    exact integral_congr_ae <| Eventually.of_forall fun z => by
      change bump t z a = bump t a z
      simp only [bump,dist_comm]
  have hν (a : X) : (∫ b,bump t a b ∂ν) = volumeAt ν t y := v _ ht _ _
  simpa [hμ,hν] using he.symm

variable [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]

omit [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] in
lemma Uniform.swap (u : Uniform μ) (v : Uniform ν) (ht : 0 < t) (x y : X) :
    density μ t x y = density ν t y x := by
  rw [density,density,bump,bump,u.same v ht x y,dist_comm]

omit [μ.IsOpenPosMeasure] in
lemma Uniform.stationary (u : Uniform μ) (v : Uniform ν) (ht : 0 < t) (hf : Continuous f) :
    (∫ x, step μ t f x ∂ν) = ∫ y, f y ∂μ := by
  have hg : Continuous (Function.uncurry fun x y => density μ t x y * f y) :=
    (u.joint ht).mul (hf.comp continuous_snd)
  unfold step
  rw [integral_integral_swap_of_hasCompactSupport hg (HasCompactSupport.of_compactSpace _)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [u.swap v ht,integral_mul_const,mass,one_mul]

theorem Uniform.unique (u : Uniform μ) (v : Uniform ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply eq_of_abs_sub_le_all
  intro ε he
  obtain ⟨t,ht,ht'⟩ := ((u.approx f.continuous he).and self_mem_nhdsWithin).exists
  have hp : 0 < t := ht'
  rw [← u.stationary v hp f.continuous,← integral_sub (int (u.continuous hp f.continuous) ν)
    (int f.continuous ν),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb := integral_mono
    (((int (u.continuous hp f.continuous) ν).sub (int f.continuous ν)).norm)
    (integrable_const ε) (fun x => by simpa using ht x)
  simpa using hb
end
end PolarHeat.Walk
