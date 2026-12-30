/-
At a relative-interior nearest-point contact, all nearest inequalities are equalities. Continuity also forces the whole gradient to vanish.
-/
import PolarHeat.PositiveBarycenter
import PolarHeat.RelativeSupport
import PolarHeat.ContactMean

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

omit [IsZLattice ℝ L] in
theorem Contact.of_interior (h : q ∈ intrinsicInterior ℝ (convexHull ℝ {z | Nearest L q z})) :
    Contact L q := by
  have he : {z | Nearest L q z} = (Exceptional.contacts L q : Set V) :=
    Set.ext fun _ => Exceptional.mem_contacts.symm
  rw [he] at h
  exact ⟨_,fun _ => Exceptional.mem_contacts,positive_barycenter _ h⟩

include k
theorem Canonical.interior_equal (ht : Riemann.Good K t)
    (h : q ∈ intrinsicInterior ℝ (convexHull ℝ {z | Nearest L q z})) (hz : Nearest L q z) :
    FlatLaw.slope K q (q-z) t = 0 := by
  apply relative_support _ ?_ h hz
  exact fun _ hw => k.normal ht hw

theorem Canonical.interior_stationary (ht : Riemann.Good K t)
    (h : q ∈ intrinsicInterior ℝ (convexHull ℝ {z | Nearest L q z})) :
    _root_.fderiv ℝ (fun y => K t 0 (proj L y)) q = 0 := by
  ext v
  exact k.contact ht (Contact.of_interior h) v
end
end PolarHeat
