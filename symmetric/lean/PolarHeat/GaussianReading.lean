/-
A positive weak heat trajectory admits an intrinsic limit against unnormalized distance Gaussians.
-/
import PolarHeat.TrialProbeLimit
import PolarHeat.SmoothedLimit
import PolarHeat.WeakPositivity

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    (ev : Evolution (generator E X) l A) {t : ℝ}

open Geometry

def reading (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : StrongDual ℝ C(X,ℝ)) (x : X) :=
  limUnder (𝓝[>] (0:ℝ)) fun s => l (probe (halfDim E) s x)

open Moving.Patch

variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}
    {χ : E → ℝ} {S : Set E} {a : E} {x y : X} {n : ℕ}
    (b : Moving.Patch x G F Z r d χ S)

include ev b

theorem local_test (hl : Positive l) (hn : halfDim E < n) (ht : 0 < t)
    (ha : a ∈ S) (hc : a ∈ (chartAt E x).target)
    {J : Type*} {q : Filter J} {u : J → E} {ε : J → ℝ}
    (hu : Tendsto u q (𝓝 a)) (he : Tendsto ε q (𝓝[>] 0)) :
    Tendsto (fun j => A t (probe (halfDim E) (ε j) (F (u j) 0))) q
      (𝓝 (observe G F r χ (n+1) l A a t t)) :=
  ((b.trial_relative (n+1) ha hc hu he).limit (ev.positive hl ht)).mp
    (b.observation_limit ev hn ht ha hu he)

theorem local_value (hl : Positive l) (hn : halfDim E < n) (ht : 0 < t)
    (ha : a ∈ S) (hc : a ∈ (chartAt E x).target) :
    reading E (A t) ((chartAt E x).symm a) = observe G F r χ (n+1) l A a t t := by
  rw [← b.base _ ha]
  exact (local_test ev b hl hn ht ha hc tendsto_const_nhds
    (tendsto_id (x:=𝓝[>] (0:ℝ)))).limUnder_eq

end
end PolarHeat.Riemann.Diffusion
