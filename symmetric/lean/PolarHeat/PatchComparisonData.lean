/-
Uniform upper, lower and forcing bounds after passing from local parameters to the manifold.
-/
import PolarHeat.ParametricTrial
import PolarHeat.UniformCenter

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
variable {P : Set E} (hP : IsCompact P) (hS : P ⊆ S)
open Real
include b hP hS

theorem size (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ P, ∀ y,
      0 ≤ trial G F r χ n a t y ∧ trial G F r χ n a t y ≤
        C * t^(-halfDim E) * exp (-(dist y (F a 0) ^ 2)/(4*t)) := by
  obtain ⟨C,hC,hc⟩ := Family.size b.moving.tensor b.moving.normal b.cutoff hP n
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,self_mem_nhdsWithin] with t ht hp a ha y
  change 0 < t at hp
  by_cases hy : y ∈ F a '' ball 0 r
  · obtain ⟨v,hv,rfl⟩ := hy
    rw [trial,(b.window a (hS ha)).value hv,(b.window a (hS ha)).distance v hv,mul_assoc]
    have hh := ht a ha v
    rwa [leader_eq] at hh
  rw [trial,Window.push,if_neg hy]
  exact ⟨le_rfl,by positivity⟩

theorem lower (n : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ P, ∀ y,
      dist y (F a 0) ≤ ρ → t^(-halfDim E) * exp (-(dist y (F a 0) ^ 2)/(4*t)) / 2 ≤
        trial G F r χ n a t y := by
  obtain ⟨ρ,hρ,hc⟩ := Family.lower b.moving.tensor b.moving.normal b.cutoff hP n
  refine ⟨min ρ (d/4),lt_min hρ (by have := b.moving.small;positivity),?_⟩
  filter_upwards [hc] with t ht a ha y hy
  have h1 : y ∈ ball x d := by
    rw [mem_ball]
    linarith [(le_min_iff.mp hy).2,b.small a (hS ha),b.moving.small,dist_triangle y (F a 0) x]
  obtain ⟨hv,he,_⟩ := b.log a (hS ha) y h1
  have he' := (b.window a (hS ha)).distance _ hv
  rw [he] at he'
  have hl := ht a ha _ (he' ▸ (le_min_iff.mp hy).1 :
    ‖Z (a,chartAt E x y)‖ ≤ ρ)
  rw [trial,b.near (hS ha) h1,he']
  rwa [leader_eq] at hl

theorem dominates (n : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a ∈ P, ∀ y,
      2 * |force G F r χ (n+1) a t y| ≤
        t^n * trial G F r χ (n+1) a t y + exp (-R/(4*t)) := by
  obtain ⟨R,hR,hc⟩ := Family.dominates b.moving.tensor b.moving.normal b.cutoff hP n
  refine ⟨R,hR,?_⟩
  filter_upwards [hc] with t ht a ha y
  by_cases hy : y ∈ F a '' ball 0 r
  · obtain ⟨v,hv,rfl⟩ := hy
    rw [force,trial,(b.window a (hS ha)).value hv,(b.window a (hS ha)).value hv]
    exact ht a ha v
  simp only [force,trial,Window.push,if_neg hy,abs_zero,mul_zero,zero_add]
  exact (exp_pos _).le
end Patch
end Moving
end
end PolarHeat.Riemann
