/-
The exponential of each prescribed generator lies in the matrix stabilizer. Near zero the converse also holds.
-/
import PolarHeat.ClosedStabilizer

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

theorem Constrained.exp_mem (h : Constrained S C D) (hu : u.val ∈ S) :
    expo u ∈ stabilizer S C D := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (Mat ι)
  letI := NormedAlgebra.restrictScalars ℚ ℝ (Mat ι →L[ℝ] Mat ι)
  obtain ⟨hc,hd⟩ := h.constraints hu
  refine ⟨hc.exp_right,hd.exp_right,(preserves_exp S u).mpr ?_⟩
  exact ((ad_projection u.property).mpr (fun Z hZ => h.closed hu hZ)).exp_right

theorem Constrained.recovers (h : Constrained S C D) :
    ∀ᶠ A : Mat ι in 𝓝 0, ∀ hA : A ∈ skew ι, expo ⟨A,hA⟩ ∈ stabilizer S C D → A ∈ S := by
  have t := (commutator (Mat ι)).continuous.tendsto 0
  rw [map_zero] at t
  filter_upwards [local_commutation (R := Mat ι),
    t.eventually (local_commutation (R := Mat ι →L[ℝ] Mat ι))] with A ha hb
  intro hA he
  obtain ⟨hc,hd,hp⟩ := he
  apply h.recognize hA (ha C hc) (ha D hd)
  apply (ad_projection (S := S) hA).mp
  exact hb S.starProjection ((preserves_exp S ⟨A,hA⟩).mp hp)

end
end PolarHeat.RotationGroup
