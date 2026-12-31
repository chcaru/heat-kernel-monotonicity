/-
The matrix distance determines the pointed quotient up to a frame-preserving isometry.
-/
import PolarHeat.GrassmannFrameQuotient

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

variable {U W : Type} [MetricSpace U] [MetricSpace W]
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {e : T ≃ₗ[ℝ] Tangent s} {p : T → U} {r : ℝ}
    {A B C : Frame s}

variable {P : Ordered s → U} {Q : Ordered s → W}

theorem Framed.equivalent (a : Framed r P) (b : Framed r Q) :
    ∃ I : U ≃ᵢ W, ∀ A, I (P A) = Q A := by
  have h (A B : Ordered s) : dist (Q A) (Q B) = dist (P A) (P B) := by
    obtain ⟨X,hX⟩ := a.sections A
    obtain ⟨Y,hY⟩ := a.sections B
    rw [← (a.orbits (ordered X) A).mpr hX,← (a.orbits (ordered Y) B).mpr hY,
      ← (b.orbits (ordered X) A).mpr hX,← (b.orbits (ordered Y) B).mpr hY]
    exact (b.distance X Y).unique (a.distance X Y)
  let f := Q ∘ Function.surjInv a.onto
  have e (A : Ordered s) : f (P A) = Q A :=
    (b.orbits _ _).mpr ((a.orbits _ _).mp (Function.surjInv_eq a.onto (P A)))
  have g : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    obtain ⟨A,rfl⟩ := a.onto x
    obtain ⟨B,rfl⟩ := a.onto y
    rw [e,e,h]
  have t : Function.Surjective f := by
    intro y
    obtain ⟨A,rfl⟩ := b.onto y
    exact ⟨_,e A⟩
  exact ⟨⟨Equiv.ofBijective f ⟨g.injective,t⟩,g⟩,e⟩

end
end PolarHeat.ThreePlane
