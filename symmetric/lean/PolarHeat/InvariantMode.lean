/-
Extend a flat eigenfunction with its classical heat evolution.
-/
import PolarHeat.InvariantBounds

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

variable {A B : V → ℝ}

/-- A heat solution with invariant initial data restricting to the indicated function. -/
structure FromFlat (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (σ : X → X ≃ᵢ X) (x : X) (φ : V → X) (A : V → ℝ) (U : ℝ → X → ℝ) : Prop where
  solution : Solution E U
  continuous : Continuous (U 0)
  invariant : PoleInvariant σ x (U 0)
  initial : ∀ v, U 0 (φ v) = A v

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem FromFlat.plus (hu : FromFlat E σ x φ A U) (hw : FromFlat E σ x φ B W) :
    FromFlat E σ x φ (A+B) (fun t y => U t y + W t y) := by
  refine ⟨hu.solution.plus hw.solution,hu.continuous.add hw.continuous,?_,?_⟩
  · intro e he y
    simp only [hu.invariant e he,hw.invariant e he]
  intro v
  simp only [Pi.add_apply,hu.initial,hw.initial]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma FromFlat.zero : FromFlat E σ x φ (fun _ => 0) (fun _ _ => 0) :=
  ⟨constant _,continuous_const,fun _ _ _ => rfl,fun _ => rfl⟩

include b in
theorem PolarRestriction.mode [IsManifold 𝓘(ℝ,E) ∞ X] (ha : RadialEigen Q Λ r A) :
    ∃ U, FromFlat E σ x φ A U ∧ ∀ t v, U t (φ v) = A v * Real.exp (-r*t) := by
  obtain ⟨g,⟨hs,hi,he,hg⟩,-⟩ := b.eigen r _ ha
  change g ∘ φ = A at hg
  let U := fun t y => g y * Real.exp (-r*t)
  have hz : U 0 = g := by funext y; simp [U]
  refine ⟨U,⟨eigen_solution hs he,by rw [hz]; exact hs.continuous,by rwa [hz],
    fun v => by rw [hz]; exact congrFun hg v⟩,?_⟩
  intro t v
  exact congrArg (· * Real.exp (-r*t)) (congrFun hg v)

end
end PolarHeat.Riemann
