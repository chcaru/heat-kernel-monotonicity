/-
The nearest-lift inequalities and equality at every strictly interior barycentric contact.
-/
import PolarHeat.TorusDerivativeZeros
import PolarHeat.PaperQuantifiers

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

include k

theorem Canonical.radial (ht : Riemann.Good K t) : Radial L (flatKernel L t) := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  intro v hv
  have h := ht.2 _ (segment_lift hv)
  have hu (a : ℝ) := k.periodized ht.1 0 (a • v)
  simp only [zero_smul,map_zero] at h
  simp only [zero_add,map_zero] at hu
  intro a ha b hb hab
  have he := h ha hb hab
  simp only [hu] at he
  exact le_of_mul_le_mul_left he (gaussianScale_pos ht.1)

theorem Canonical.normal (ht : Riemann.Good K t) (hz : Nearest L q z) :
    FlatLaw.slope K q (q-z) t ≤ 0 := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  rw [k.slope ht.1]
  have hp : 0 < (4*t)⁻¹ := by have := ht.1;positivity
  exact mul_nonpos_of_nonneg_of_nonpos (gaussianScale_pos ht.1).le
    ((k.radial ht).normal (flat_periodic _ _) (theta_deriv L hp q) hz)

theorem Canonical.contact (ht : Riemann.Good K t) (hc : Contact L q) (v : V) :
    FlatLaw.slope K q v t = 0 := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  have hp : 0 < (4*t)⁻¹ := by have := ht.1;positivity
  rw [k.slope ht.1,contact_vanish L hp (k.radial ht) hc]
  simp
end
end PolarHeat
