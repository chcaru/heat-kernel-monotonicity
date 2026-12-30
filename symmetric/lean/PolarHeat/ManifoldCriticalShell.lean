/-
A nonzero leading projection supplies one fixed nonzero radial derivative at early times.
-/
import PolarHeat.ManifoldContactFinite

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

theorem Restricted.critical_shell {x : V} {S : Finset V} (ht : Contact Λ x)
    (hl : Location Λ (compactPeriods Q Λ) x S)
    (ho : ∃ u ∈ S, (∑ c ∈ S, -⟪x-c,x-u⟫ * amp Q (x-c)) ≠ 0) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    (∀ c, Nearest Λ x c → ∀ t, Good K t →
      HasDerivAt (fun u : ℝ => G t (u • (x-c))) 0 1) ∧ {t | Good K t}.Finite ∧
    ∃ c, Nearest Λ x c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ d : ℝ, d ≠ 0 ∧
      HasDerivAt (fun u : ℝ => G t (u • (x-c))) d 1 := by
  intro G
  obtain ⟨u,hu,hn⟩ := ho
  have h₀ := (hl.points u).mp hu
  have hd : 0 < ∑ c ∈ S, amp Q (x-c) :=
    Finset.sum_pos (fun _ _ => exp_pos _) ⟨_,hu⟩
  have he := q.contact_finite s k ht (div_ne_zero hn hd.ne') ((q.contact_logs s k hl).1 (x-u))
  refine ⟨fun c hc t hg => ?_,he.1,u,h₀,?_⟩
  · have ha := q.contact_endpoint s k hc hg.1
    change HasDerivAt (fun u : ℝ => G t (u • (x-c))) (fderiv ℝ (G t) x (x-c)) 1 at ha
    have hG : fderiv ℝ (G t) x = 0 := q.contact_gradient s k ht hg
    rw [hG] at ha
    exact ha
  filter_upwards [he.2,self_mem_nhdsWithin] with t ha hb
  exact ⟨_,ha,q.contact_endpoint s k h₀ hb⟩
end
end PolarHeat.Riemann
