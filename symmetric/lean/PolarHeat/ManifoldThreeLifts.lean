/-
The full three-lift statement for a connected component of equal spheres.
-/
import PolarHeat.ManifoldForkLimit

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Deck
variable {z v : V}
include q

open Real Geometry Module

theorem Restricted.sphere_edge_limit {i j l : ι} (h : curved Q = ⊤) (ha : isolated Q i)
    (hc : ∀ b, Flips.Together Q Λ i b) (hs : axis Q i ∉ Λ)
    (hm : ∀ b, (Q b).m = (Q i).m) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (∀ᶠ u in 𝓝 (1/3:ℝ), ∀ c,
      (Nearest Λ (forkPath Q i j l u) c ↔ c = 0 ∨ c = axis Q i + axis Q j ∨
        c = axis Q i + axis Q l) ∧
      (Nearest Λ (forkPath Q i j l u) c →
        InCell (compactPeriods Q Λ) (forkPath Q i j l u-c) ∧
        Single (compactPeriods Q Λ) (forkPath Q i j l u-c) ∧
        ∃ σ : Equiv.Perm ι, ∀ a, (Q a).m = (Q (σ a)).m ∧
          |⟪(Q a).a,forkPath Q i j l u-c⟫| = |⟪(Q (σ a)).a,forkPath Q i j l u⟫|)) ∧
    let F := fun t u => K t (q.expo 0) (q.expo (q.J.axis (forkPath Q i j l u)))
    let B := (Q i).m / 2 * (2*fSlope (1/3) - fSlope (2/3))
    (∀ t, Good K t → HasDerivAt (F t) 0 (1/3)) ∧
    Tendsto (fun t => deriv (log ∘ F t) (1/3)) (𝓝[>] (0:ℝ)) (𝓝 B) ∧ B < 0 ∧
    {t | Good K t}.Finite := by
  obtain ⟨g,_,_,hb,_⟩ := q.presentation s
  haveI := g.discrete
  have p := periods_compact hb.central
  have hf := Flips.fork p hc hs hm hij hil hjl
  have he := Flips.generated p h ha hc hs hm
  refine ⟨?_,q.fork_limit s k hf he⟩
  filter_upwards [hf.near_three p he,hf.regular_lifts p he] with u hu hu' c
  exact ⟨hu c,hu' c⟩
end
end PolarHeat.Riemann
