/-
Pass from exponential coordinates to the full quotient of ordered frames.
-/
import PolarHeat.GrassmannFrameSet

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

variable {U W : Type} [MetricSpace U] [MetricSpace W]
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {e : T ≃ₗ[ℝ] Tangent s} {p : T → U} {r : ℝ}
    {A B C : Frame s}

omit [FiniteDimensional ℝ T] in
theorem Describes.framed (d : Describes r p e) :
    ∃ P : Ordered s → U, Framed r P ∧ ∀ x, P (ordered (e x)) = p x := by
  choose f hf using fun A : Ordered s => d.frames A.val A.property
  let P := p ∘ f
  have ho (a b : Ordered s) : P a = P b ↔ Same a.val b.val := by
    rw [show P a = p (f a) from rfl,show P b = p (f b) from rfl,d.endpoints]
    constructor
    · intro h
      exact Same.trans a.property (point_stiefel _) b.property (hf a).symm
        (Same.trans (point_stiefel _) (point_stiefel _) b.property h (hf b))
    intro h
    exact Same.trans (point_stiefel _) a.property (point_stiefel _) (hf a)
      (Same.trans a.property b.property (point_stiefel _) h (hf b).symm)
  have hm (x) : P (ordered (e x)) = p x := (d.endpoints _ _).mpr (hf _)
  refine ⟨P,⟨d.positive,?_,ho,fun A => ⟨_,hf A⟩,?_⟩,hm⟩
  · intro y
    obtain ⟨x,rfl⟩ := d.onto y
    exact ⟨_,hm x⟩
  intro X Y
  obtain ⟨x,rfl⟩ := e.surjective X
  obtain ⟨y,rfl⟩ := e.surjective Y
  rw [hm,hm]
  exact d.distance _ _

end
end PolarHeat.ThreePlane
