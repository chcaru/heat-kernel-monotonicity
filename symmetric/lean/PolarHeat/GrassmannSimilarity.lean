/-
Frame-preserving similarity for the different metric normalizations.
-/
import PolarHeat.GrassmannDistanceScale

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

variable {U W : Type} [MetricSpace U] [MetricSpace W]
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {e : T ≃ₗ[ℝ] Tangent s} {p : T → U} {r : ℝ}
    {A B C : Frame s}

variable {P : Ordered s → U} {Q : Ordered s → W} {u : ℝ}

open Real

theorem Framed.similarity [CompactSpace U] (a : Framed r P) (b : Framed u Q) :
    ∃ e : U ≃ₜ W, Walk.Rescales e (√(r/u)) ∧ ∀ A, e (P A) = Q A := by
  let f := Q ∘ Function.surjInv a.onto
  have h (A : Ordered s) : f (P A) = Q A :=
    (b.orbits _ _).mpr ((a.orbits _ _).mp (Function.surjInv_eq a.onto (P A)))
  have hpos : 0 < √(r/u) := Real.sqrt_pos.mpr (div_pos a.positive b.positive)
  have he (x y) : dist (f x) (f y) = √(r/u) * dist x y := by
    obtain ⟨A,rfl⟩ := a.onto x
    obtain ⟨B,rfl⟩ := a.onto y
    rw [h,h,a.scale b]
  have g : Function.Bijective f := by
    constructor
    · intro x y e
      apply dist_eq_zero.mp
      apply (mul_eq_zero.mp _).resolve_left hpos.ne'
      rw [← he,e,dist_self]
    intro y
    obtain ⟨A,rfl⟩ := b.onto y
    exact ⟨_,h A⟩
  have c : Continuous (Equiv.ofBijective f g) := by
    apply Metric.continuous_iff.mpr
    intro y ε hp
    refine ⟨_,div_pos hp hpos,fun x hx => ?_⟩
    change dist (f x) (f y) < ε
    rw [he]
    exact (lt_div_iff₀' hpos).mp hx
  exact ⟨c.homeoOfEquivCompactToT2,⟨hpos,he⟩,h⟩

end
end PolarHeat.ThreePlane
