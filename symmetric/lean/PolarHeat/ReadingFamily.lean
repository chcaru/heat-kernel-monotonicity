/-
All spatial derivatives of the measured limit are continuous over any compact family of positive times.
-/
import PolarHeat.IntrinsicProbeLimit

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

variable {I : Type} [TopologicalSpace I] [CompactSpace I] [Nonempty I] {τ : C(I,ℝ)}
include ev

theorem Evolution.local_family (hl : Positive l) (hτ : ∀ i, 0 < τ i) (m : ℕ) (x : X) :
    ∃ W : X → C(I,ℝ), ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,C(I,ℝ)) m W x ∧
      ∀ᶠ y in 𝓝 x, ∀ i, W y i = reading E (A (τ i)) y := by
  obtain ⟨G,F,Z,r,d,h⟩ := moving (E:=E) x
  obtain ⟨χ,S,b⟩ := h.patch
  obtain ⟨n,hn⟩ := exists_nat_gt (halfDim E + 2 * (m:ℝ))
  obtain ⟨i,_,hi⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty τ.continuous.continuousOn
  have h₀ : 2 * (m:ℝ) < -halfDim E + (↑(n+1:ℕ):ℝ) := by push_cast;linarith
  obtain ⟨W,hW,e⟩ := b.observation ev h₀ (fun j => (hτ j).le) (fun _ => le_rfl)
    hτ (hτ i).le (fun j => hi (Set.mem_univ j))
  have he : halfDim E < n := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hx := mem_chart_source E x
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds hx)
  have hw : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,C(I,ℝ)) m W (chartAt E x x) :=
    contMDiffAt_iff_contDiffAt.mpr (hW.contDiffAt (b.domain.mem_nhds b.center))
  refine ⟨W ∘ chartAt E x,hw.comp x (hc.of_le (WithTop.coe_le_coe.mpr le_top)),?_⟩
  filter_upwards [((chartAt E x).open_source.mem_nhds hx),
    hc.continuousAt.eventually (b.domain.mem_nhds b.center)] with y hy hv j
  have H := local_value ev b hl he (hτ j) hv ((chartAt E x).map_source hy)
  rw [(chartAt E x).left_inv hy] at H
  exact (e _ hv j).trans H.symm

end
end PolarHeat.Riemann.Diffusion
