/-
A Gaussian penalty uniform in both the intermediate time and the perturbed target.
-/
import PolarHeat.DetourGap
import PolarHeat.SplitGaussian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

variable {g : T → Form T} {U : Set T} {χ : T → ℝ}
    {f : ℝ → T → ℝ} {n : ℕ} {t : ℝ}

namespace Window

variable (w : Window E φ g U)

open Reflections Real

variable {j b l : ℕ} {s ρ : ℝ}
include w

def GapAt (φ : T → X) (χ : T → ℝ) (a : T) (ρ : ℝ) : Prop :=
  ∀ y ∈ tsupport χ, ¬(χ =ᶠ[𝓝 y] fun _ => 1) →
    ‖a‖ + 6*ρ ≤ ‖y‖ + dist (φ a) (φ y)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma penalty (ha : a ∈ U) (hd : GapAt φ χ a ρ)
    (hp : 0 < ρ) (hx : x ∈ ball (φ a) ρ) {y : T} (hy : y ∈ U)
    (hm : y ∈ tsupport χ) (hn : ¬(χ =ᶠ[𝓝 y] fun _ => 1))
    (hs : 0 < s) (ht : s < t) :
    exp ((ρ^2 - dist x (φ y)^2)/(4*(t-s))) * exp ((ρ^2 - ‖y‖^2)/(4*s)) ≤
      exp (-((‖a‖+2*ρ)^2)/(4*t)) := by
  have hv := hd _ hm hn
  rw [mem_ball] at hx
  have h₁ := dist_triangle (φ a) x (φ y)
  have h₂ := dist_triangle (φ a) (φ 0) (φ y)
  have h₃ := dist_triangle (φ y) x (φ 0)
  have h₄ := dist_triangle x (φ a) (φ 0)
  rw [dist_comm (φ a) x] at h₁
  rw [w.distance _ ha,dist_comm (φ 0),w.distance _ hy] at h₂
  rw [w.distance _ hy,dist_comm (φ y)] at h₃
  rw [w.distance _ ha] at h₄
  apply split_gaussian hs ht hp (by positivity) <;> linarith
end Window
end
end PolarHeat.Riemann
