/-
Change tangent coordinates by an isometry, including the initial differential of the Riemannian exponential.
-/
import PolarHeat.OrientedGrassmannModel

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (e : T ≃ₗ[ℝ] Tangent s)

variable {X : Type} [MetricSpace X] {r : ℝ} {p : T → X}

omit [FiniteDimensional ℝ T] in
theorem Describes.precompose {e : T ≃ₗ[ℝ] Tangent s} (d : Describes r p e)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : W ≃ₗᵢ[ℝ] T)
    {q : W → X} (h : ∀ w, q w = p (f w)) :
    Describes r q (f.toLinearEquiv.trans e) := by
  refine ⟨d.positive,?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨v,rfl⟩ := d.onto x
    exact ⟨_,(h (f.symm v)).trans (by rw [f.apply_symm_apply])⟩
  · intro v
    change ∑ a, ∑ i, (e (f v) a i)^2 = _
    rw [d.scale,f.norm_map]
  · intro x y;rw [h,h];exact d.endpoints _ _
  · intro A ha
    obtain ⟨x,hx⟩ := d.frames A ha
    obtain ⟨w,rfl⟩ := f.surjective x
    exact ⟨w,hx⟩
  intro x y;rw [h,h];exact d.distance _ _

end ThreePlane
end
end PolarHeat
