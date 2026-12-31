/-
Conjugacy of finite walks, including the last Gaussian used to recover densities.
-/
import PolarHeat.RescaledGaussian

open Filter MeasureTheory Real
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {e : X ≃ₜ Y} {c s t : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y}

variable (h : Rescales e c)
include h

lemma Rescales.density_eq (μ : Measure X) (t) (x y : X) :
    density (μ.map e) (c^2*t) (e x) (e y) = density μ t x y := by
  rw [density,density,h.bump_eq,h.mass]

lemma Rescales.average (μ : Measure X) (t) :
    Function.Semiconj (fun f : Y → ℝ => f ∘ e)
      (step (μ.map e) (c^2*t)) (step μ t) := by
  intro f
  funext x
  simp only [Function.comp_def,step,e.measurableEmbedding.integral_map,h.density_eq]

lemma Rescales.walk_eq (μ : Measure X) (t) (n : ℕ) (f : Y → ℝ) :
    walk (μ.map e) (c^2*t) n f ∘ e = walk μ t n (f ∘ e) := by
  rw [walk,walk,mul_div_assoc]
  exact (h.average μ _).iterate_right _ f

lemma Rescales.probe_eq (μ : Measure X) (t s : ℝ) (x y : X) :
    probe (μ.map e) (c^2*t) (c^2*s) (e x) (e y) = probe μ t s x y := by
  funext n
  have he := congrFun (h.walk_eq μ t n (density (μ.map e) (c^2*s) (e y))) x
  rw [show density (μ.map e) (c^2*s) (e y) ∘ e = density μ s y from
    funext (h.density_eq μ s y)] at he
  exact he

end
end PolarHeat.Walk
