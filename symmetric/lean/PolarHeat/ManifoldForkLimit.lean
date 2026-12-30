/-
The sphere-edge logarithmic derivative tends to a strictly negative number.
-/
import PolarHeat.ManifoldForkSlope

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

theorem Restricted.fork_limit {i j l : ι} (h : Fork Q Λ i j l)
    (hL : Λ = allowed Q Λ) :
    let F := fun t u => K t (q.expo 0) (q.expo (q.J.axis (forkPath Q i j l u)))
    let B := (Q i).m / 2 * (2*fSlope (1/3) - fSlope (2/3))
    (∀ t, Good K t → HasDerivAt (F t) 0 (1/3)) ∧
    Tendsto (fun t => deriv (log ∘ F t) (1/3)) (𝓝[>] (0:ℝ)) (𝓝 B) ∧ B < 0 ∧
    {t | Good K t}.Finite := by
  intro F B
  obtain ⟨_,_,_,hc,_⟩ := q.presentation s
  have p := periods_compact hc.central
  have ht := (h.triple p hL).contact
  have hn : B < 0 := mul_neg_of_pos_of_neg (half_pos (p.pos _)) third_sign
  have hl := q.fork_slope s k h hL
  let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
  have ha := q.contact_finite s k (v := along Q i j l) (b := fun _ => 1) ht hn.ne
    (by simpa only [one_mul] using! hl)
  refine ⟨fun t hg => ?_,?_,hn,ha.1⟩
  · have hu : fderiv ℝ (G t) (tip Q i j l) = 0 := q.contact_gradient s k ht hg
    have hd : Differentiable ℝ (G t) := (q.flat_facts s k t hg.1).1.differentiable (by decide)
    have he := fork_path_deriv Q i j l (hd _)
    rw [hu] at he
    exact he
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hh
  have hf := q.flat_facts s k t hh
  have hd : Differentiable ℝ (G t) := hf.1.differentiable (by decide)
  have he : DifferentiableAt ℝ (log ∘ G t) (tip Q i j l) :=
    (hd _).log (hf.2.2 _).ne'
  exact (fork_path_deriv Q i j l he).deriv.symm
end
end PolarHeat.Riemann
