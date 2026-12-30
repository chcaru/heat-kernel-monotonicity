/-
Uniform norm control of a heat residual by its forcing, for any positive observation time.
-/
import PolarHeat.ResidualClosure
import PolarHeat.TrialDuhamel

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

namespace Residual

lemma upper (h : Residual E μ K t x f z) (k : HeatKernel E μ K) (ht : 0 < t)
    (hf : ∀ s ∈ Set.Ioo 0 t, ∀ y, f s y ≤ b) : z ≤ t * b := by
  by_contra! hn
  let δ := (z-t*b)/(1+t)
  have hd : 0 < δ := div_pos (sub_pos.mpr hn) (by positivity)
  have hh : (1+t)*δ = z-t*b := mul_div_cancel₀ _ (by positivity)
  obtain ⟨u,g,A,hu,ha,he,hg⟩ := h _ (half_pos hd)
  have hb := hu.scalar k ht (ha t ht x) (b := b + δ/2)
    (fun s hs y => by linarith [(abs_le.mp (hg s hs y)).2,hf s hs y])
  linarith [(abs_le.mp he).1]

lemma bound (h : Residual E μ K t x f z) (k : HeatKernel E μ K) (ht : 0 < t)
    (hf : ∀ s ∈ Set.Ioo 0 t, ∀ y, |f s y| ≤ b) : |z| ≤ t * b := by
  rw [abs_le]
  refine ⟨?_,h.upper k ht (fun s hs y => (abs_le.mp (hf s hs y)).2)⟩
  have he := (h.smul k (-1)).upper k ht (b := b)
    (fun s hs y => by linarith [(abs_le.mp (hf s hs y)).1])
  linarith

omit [CompactSpace X] in
lemma agree (h : Residual E μ K t x f z) (he : ∀ s ∈ Set.Ioo 0 t, ∀ y, f s y = g s y) :
    Residual E μ K t x g z := by
  apply closed
  intro ε hε
  exact ⟨f,z,h,by simpa using hε.le,fun s hs y => by simpa [he s hs y] using hε.le⟩

end Residual
end
end PolarHeat.Riemann
