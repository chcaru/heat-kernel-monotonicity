/-
Changing all distances by c changes the distance Gaussian time by c squared.
-/
import PolarHeat.WalkKernel

open Filter MeasureTheory Real
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {e : X ≃ₜ Y} {c s t : ℝ}

structure Rescales (e : X ≃ₜ Y) (c : ℝ) : Prop where
  pos : 0 < c
  dist_eq : ∀ x y, dist (e x) (e y) = c * dist x y

variable (h : Rescales e c)
include h

lemma Rescales.bump_eq (t : ℝ) (x y : X) : bump (c^2*t) (e x) (e y) = bump t x y := by
  rw [bump,bump,h.dist_eq,mul_pow,← mul_neg,
    show 4*(c^2*t) = c^2*(4*t) by ring,mul_div_mul_left _ _ (pow_ne_zero _ h.pos.ne')]

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X}

lemma Rescales.mass (μ : Measure X) (t : ℝ) (x : X) :
    volumeAt (μ.map e) (c^2*t) (e x) = volumeAt μ t x := by
  simp only [volumeAt,e.measurableEmbedding.integral_map,h.bump_eq]

lemma Rescales.uniform (u : Uniform μ) : Uniform (μ.map e) := by
  intro t ht a b
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  have hc := pow_pos h.pos 2
  rw [← mul_div_cancel₀ t hc.ne',h.mass,h.mass,u _ (div_pos ht hc)]

end
end PolarHeat.Walk
