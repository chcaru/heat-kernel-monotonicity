/-
The triangle law on an arbitrary full lattice with infinitely many good times.
-/
import PolarHeat.AcuteTriangle

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

include k

theorem Canonical.stationary (h : {t | Riemann.Good K t}.Infinite) : Stationary L := by
  apply stationary_of_infinite
  exact h.mono fun t ht => ⟨ht.1,(weak_flat_iff L t).mpr (k.radial ht)⟩

theorem Canonical.triangle (h : {t | Riemann.Good K t}.Infinite) : TriangleLaw L :=
  ((k.stationary h).factor (Split.trivial L)).triangle

theorem Canonical.acute (h : {t | Riemann.Good K t}.Infinite)
    (hp : ∀ p, Nearest L q p ↔ p = x ∨ p = y ∨ p = z)
    (hq : q ∈ affineSpan ℝ ({x,y,z} : Set V))
    (hx : 0 < ⟪y-x,z-x⟫) (hy : 0 < ⟪x-y,z-y⟫) (hz : 0 < ⟪x-z,y-z⟫) :
    dist x y = dist x z ∧ dist x y = dist y z := by
  obtain ⟨h₁,h₂⟩ := k.triangle h (acute_triple hp hq hx hy hz)
  rw [dist_comm x y, dist_comm x z,dist_eq_norm,dist_eq_norm,dist_eq_norm]
  constructor
  · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₂.symm
  rw [← sub_sub_sub_cancel_right y z x]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  conv_rhs => rw [norm_sub_sq_real]
  linarith
end
end PolarHeat
