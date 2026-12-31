/-
Remove the final smoothing, jointly with variation of the pole in its chart.
-/
import PolarHeat.SmoothedEvaluation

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
variable [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]

open Diffusion
include b

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    {I : Type} [TopologicalSpace I] [CompactSpace I] {c τ : C(I,ℝ)} {T : ℝ}
    (ev : Evolution (generator E X) l A)

include ev

theorem observation_limit (hn : halfDim E < n) (ht : 0 < t) (ha : a ∈ S)
    {J : Type*} {u : J → E} {ε : J → ℝ} {q : Filter J}
    (hu : Tendsto u q (𝓝 a)) (he : Tendsto ε q (𝓝[>] 0)) :
    Tendsto (fun j => A t (profile G F r χ (n+1) (u j) (ε j))) q
      (𝓝 (observe G F r χ (n+1) l A a t t)) := by
  let f : C(Set.Icc (0:ℝ) 1,ℝ) := ⟨fun v => t+v.val,by fun_prop⟩
  let g := ContinuousMap.const (Set.Icc (0:ℝ) 1) t
  have h₀ : 2 * ((0:ℕ):ℝ) < -halfDim E + (↑(n+1:ℕ):ℝ) := by push_cast;linarith
  obtain ⟨W,hW,h⟩ := b.observation ev (τ:=f) (c:=g) h₀ (fun _ => ht.le)
    (fun i => le_add_of_nonneg_right i.property.1)
    (fun i => add_pos_of_pos_of_nonneg ht i.property.1) (show 0 ≤ t+1 by positivity)
    (fun i => add_le_add_right i.property.2 t)
  let w := Set.projIcc (0:ℝ) 1 zero_le_one
  have h₁ : Tendsto (fun j => w (ε j)) q (𝓝 (w 0)) :=
    continuous_projIcc.continuousAt.tendsto.comp (he.mono_right nhdsWithin_le_nhds)
  have hz : W a (w 0) = observe G F r χ (n+1) l A a t t := by
    rw [h _ ha]
    simp [f,g,w]
  rw [← hz]
  apply (((hW.continuousOn.continuousAt (b.domain.mem_nhds ha)).tendsto.comp hu).eval h₁).congr'
  filter_upwards [hu.eventually (b.domain.mem_nhds ha),he.eventually self_mem_nhdsWithin,
    (he.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)] with j hj hε hε'
  simp only [Function.comp_apply,h _ hj]
  have hw : w (ε j) = ⟨ε j,le_of_lt hε,le_of_lt hε'⟩ := Set.projIcc_of_mem _ _
  rw [hw]
  exact (ev.duhamel (b.test_profile hn hj) ht.le hε).symm

end Patch
end Moving
end
end PolarHeat.Riemann
