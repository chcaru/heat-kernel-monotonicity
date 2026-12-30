/-
The residual comparison is equivariant under arbitrary isometries.
-/
import PolarHeat.ResidualClosure
import PolarHeat.HeatIsometry

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    {s b : ℝ} {x : X} {ε : ℝ}

variable {A B : ℝ → X → ℝ}

variable {z w : ℝ}

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

omit [CompactSpace X] [MeasurableSpace X] in
theorem Trial.move (h : Trial E u f) (e : X ≃ᵢ X) :
    Trial E (fun s y => u s (e y)) (fun s y => f s (e y)) where
  continuous := h.continuous.comp (f := fun p : ℝ × X => (p.1,e p.2))
    (continuous_fst.prodMk (e.continuous.comp continuous_snd)).continuousOn
    (fun _ hp => ⟨hp.1,Set.mem_univ _⟩)
  residual := h.residual.comp (f := fun p : ℝ × X => (p.1,e p.2))
    (continuous_fst.prodMk (e.continuous.comp continuous_snd)).continuousOn
    (fun _ hp => ⟨hp.1,Set.mem_univ _⟩)
  twice s hs := Change.twice E E e (h.twice s hs)
  equation s hs y := by
    change HasDerivAt _ (laplacian E (u s ∘ e) y + f s (e y)) s
    rw [Change.laplace E E e y (h.twice s hs)]
    exact h.equation s hs (e y)

theorem Initial.move (h : Initial μ K u A) (hu : Trial E u f)
    (k : HeatKernel E μ K) (e : X ≃ᵢ X) :
    Initial μ K (fun s y => u s (e y)) (fun s y => A s (e y)) := by
  intro t ht x
  refine (h t ht (e x)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  have hh := (k.solves _ (hu.time hs.1)).map E e.symm
  exact congrFun (hh.unique (k.solves _ ((hu.time hs.1).comp e.continuous))
    (by simp [action]) (sub_nonneg.mpr hs.2.le)) x

theorem Residual.move (e : X ≃ᵢ X) (h : Residual E μ K t (e x) f z)
    (k : HeatKernel E μ K) : Residual E μ K t x (fun s y => f s (e y)) z := by
  intro ε he
  obtain ⟨u,g,A,hu,ha,hi,hg⟩ := h ε he
  exact ⟨_,_,_,hu.move e,ha.move hu k e,hi,fun s hs y => hg s hs (e y)⟩
end
end PolarHeat.Riemann
