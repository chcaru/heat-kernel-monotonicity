/-
Control invariant initial data on the whole space by their values on the flat.
-/
import PolarHeat.SolutionContraction
import PolarHeat.PolarRestriction

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {U W : ℝ → X → ℝ} {t r : ℝ} {f g : X → ℝ}

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V} {n : ι → ℕ}
    {σ : X → X ≃ᵢ X} {x : X} {φ : V → X} {T : V ≃ₗᵢ[ℝ] V}
    (b : PolarRestriction E σ x Q Λ φ)

include b

lemma PolarRestriction.transfer_bound (hf : Continuous f) (hi : PoleInvariant σ x f)
    (h : ∀ v, f (φ v) ≤ r) : ∀ y, f y ≤ r := by
  let g : X → ℝ := fun y => min (f y) r
  have hg : PoleInvariant σ x g := by
    intro U hu y
    simp only [g,hi _ hu]
  have he : g = f := (b.extend _ (b.restrict f hf hi)).unique
    ⟨hf.min continuous_const,hg,funext fun v => min_eq_left (h v)⟩ ⟨hf,hi,rfl⟩
  exact fun y => min_eq_left_iff.mp (congrFun he y)

lemma PolarRestriction.contract [CompactSpace X]
    (hu : Solution E U) (hw : Solution E W)
    (hf : Continuous (U 0)) (hg : Continuous (W 0))
    (hi : PoleInvariant σ x (U 0)) (hj : PoleInvariant σ x (W 0))
    (h : ∀ v, |U 0 (φ v) - W 0 (φ v)| ≤ r) (ht : 0 ≤ t) :
    ∀ y, |U t y - W t y| ≤ r := by
  apply hu.contract hw _ ht
  apply b.transfer_bound (f := fun y => |U 0 y - W 0 y|) (hf.sub hg).abs _ h
  intro A ha y
  simp only [hi _ ha,hj _ ha]

end
end PolarHeat.Riemann
