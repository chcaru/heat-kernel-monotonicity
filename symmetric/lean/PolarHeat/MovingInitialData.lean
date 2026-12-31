/-
Move smooth data by flat translations. The resulting family is smooth in uniform norm on the entire manifold.
-/
import PolarHeat.ActionFunctional
import PolarHeat.PreservedPoleData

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

open Harmonic
variable {m : ℕ}

variable {σ : X → X ≃ᵢ X} {f : X → ℝ} {t : ℝ}

open Geometry

omit k [MeasurableSpace X] [BorelSpace X] in
set_option maxHeartbeats 550000 in
theorem Restricted.shift_data [CompactSpace X] (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) :
    ∃ (e : V → X ≃ᵢ X) (H : V → C(X,ℝ)), ContDiff ℝ ∞ H ∧
      (∀ z, ⇑(H z) = f ∘ e z) ∧
      ∀ z y, e z (q.expo (q.J.axis y)) = q.expo (q.J.axis (z+y)) := by
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨B⟩ := s.reflections
  obtain ⟨g,hp,hx,_⟩ := q.presentation s
  let T : Transvection g.M := ⟨g.T.pole,g.T.chart,g.T.mem,B.metric⟩
  let H (z : V) : C(X,ℝ) := ⟨f ∘ T.shift z,hf.continuous.comp (T.shift z).continuous⟩
  refine ⟨T.shift,H,?_,fun _ => rfl,fun z y => ?_⟩
  · apply contDiffOn_univ.mp
    apply Parameter.Smooth.smooth (G := E) isOpen_univ
    intro x a _ w hw
    have h₁ : ContMDiffAt 𝓘(ℝ,V × E) 𝓘(ℝ,V) ∞ (fun p => (1/2:ℝ) • p.1) (a,w) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.smul contDiffAt_fst)
    have h₂ : ContMDiffAt 𝓘(ℝ,V × E) 𝓘(ℝ,E) ∞ Prod.snd (a,w) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
    have h₃ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm w :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hw)
    have ht : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ T.chart := by
      change ContMDiff _ _ _ g.T.chart
      rw [hx]
      exact q.smooth.comp q.J.axis.toContinuousLinearMap.contMDiff
    have hv := ((B.point (T.chart 0)).2.2.1 _).comp (a,w) (h₃.comp _ h₂)
    have hm := ((Reflection.smooth B) _).comp (a,w) (((ht _).comp _ h₁).prodMk hv)
    exact contMDiffAt_iff_contDiffAt.mp ((hf _).comp _ hm)
  have h := T.on_flat z y
  change T.shift z (g.T.chart y) = g.T.chart (z+y) at h
  rw [hx] at h
  exact h

end
end PolarHeat.Riemann
