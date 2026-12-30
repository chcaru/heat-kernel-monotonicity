/-
The intrinsic B3 flat matches the standard rotation angles and periods.
-/
import PolarHeat.RealFlatCoordinates
import PolarHeat.GrassmannDiagonalPeriods
import PolarHeat.GrassmannMatrixRigidity
import PolarHeat.GrassmannOrientationSystem
import PolarHeat.MatchedPeriods

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow CartanMatrix ThreePlane

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ShortBasis
variable {M} {f : Fin 3 → Fin s → T} (d : M.ShortBasis X r s f)
include d

variable [FiniteDimensional ℝ T]

variable (ht : finrank ℝ T = (3+s)*3)

open Real ClassicalType
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ℝ} {c : Fin (2+1) → W} (L : W ≃ₗᵢ[ℝ] F)
    (hx : ∀ i, X i = π • L (PDE.rescale ρ (c i)))
include hx

theorem angles (x : W) :
    d.coordinates ht (L x) = axes s (fun i => π * ClassicalType.entry ρ c x i) := by
  ext p i
  rw [d.flat_coordinates,hx,real_inner_smul_left,L.inner_map_map]
  rfl

theorem matched (a : Chart ρ c) (hg : ∀ x : W, M.point (L x) = M.o ↔ x ∈ ClassicalType.even c) :
    M.MatchedPeriods F (orientation (d.coordinates ht)) := by
  let D := ThreePlane.system (d.coordinates ht)
  refine ⟨d.flat,d.grassmann_triples ht,system_rigid _ d.active,?_⟩
  intro z
  obtain ⟨x,rfl⟩ := L.surjective z
  rw [hg,same_frame _ (one_mem _) (D.shift_mem _),frame_one]
  change x ∈ ClassicalType.even c ↔ Same (first s) (ThreePlane.point (d.coordinates ht (L x)))
  rw [d.angles ht L hx,ThreePlane.periods s a]

end ShortBasis

end SymmetricPair
end
end PolarHeat
