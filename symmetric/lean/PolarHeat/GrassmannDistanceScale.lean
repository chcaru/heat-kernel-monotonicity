/-
Matrix angular norms and distances under change of the squared angular speed.
-/
import PolarHeat.GrassmannFrameIsometry
import PolarHeat.ScaledComparison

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

theorem length_scale (hr : 0 < r) (hu : 0 < u) (X : Tangent s) :
    length u X = √(r/u) * length r X := by
  rw [length,length,← Real.sqrt_mul (div_nonneg hr.le hu.le)]
  congr 1
  field_simp

theorem Framed.scale (a : Framed r P) (b : Framed u Q) (A B : Ordered s) :
    dist (Q A) (Q B) = √(r/u) * dist (P A) (P B) := by
  obtain ⟨X,hX⟩ := a.sections A
  obtain ⟨Y,hY⟩ := a.sections B
  rw [← (a.orbits (ordered X) A).mpr hX,← (a.orbits (ordered Y) B).mpr hY,
    ← (b.orbits (ordered X) A).mpr hX,← (b.orbits (ordered Y) B).mpr hY]
  obtain ⟨⟨Z,hZ,e⟩,l⟩ := a.distance X Y
  obtain ⟨⟨T,hT,f⟩,m⟩ := b.distance X Y
  apply le_antisymm
  · rw [e,← length_scale a.positive b.positive]
    exact m ⟨Z,hZ,rfl⟩
  rw [f,length_scale a.positive b.positive]
  exact mul_le_mul_of_nonneg_left (l ⟨T,hT,rfl⟩) (Real.sqrt_nonneg _)

end
end PolarHeat.ThreePlane
