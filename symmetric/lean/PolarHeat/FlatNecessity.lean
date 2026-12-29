/-
Necessity for all flat tori. There are no data assumptions on
the lattice besides discreteness and full real span. The proof
uses both time expansions and retains every spectral tie.
-/
import PolarHeat.Scale
import PolarHeat.FlatMetric
import PolarHeat.SpectralTrace

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open Module

variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

/-- Express a discrete full period group in a real coordinate basis. -/
theorem basis_of_periods : ∃ (d : ℕ) (b : Basis (Fin d) ℝ V), periods b = L := by
  let B := Module.finBasis ℤ L
  exact ⟨_, B.ofZLatticeBasis ℝ L, B.ofZLatticeBasis_span ℝ L⟩

/-- For a fixed point and direction, an infinite set of zeros of
the differential forces the identity at all positive times. -/
theorem torus_zeros (x v : V) {S : Set ℝ} (hi : S.Infinite)
    (hz : ∀ t ∈ S, 0 < t ∧ dtheta L (4 * t)⁻¹ x v = 0) :
    ∀ s, 0 < s → dtheta L s x v = 0 := by
  letI : MeasurableSpace V := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  obtain ⟨d, b, rfl⟩ := basis_of_periods L
  have eq (t : ℝ) (ht : 0 < t) : dtheta (periods b) (4 * t)⁻¹ x v = 0 ↔
      (spectralSeries b x v).value t = 0 := by
    rw [dpoisson b ht, mul_eq_zero, or_iff_right (poissFactor_pos b (by positivity)).ne']
  have he (t : ℝ) (ht : 0 < t) : (spectralSeries b x v).value t = 0 ↔
      (distanceSeries (periods b) x v).value (4 * t)⁻¹ = 0 := by
    have hp : 0 < (4 * t)⁻¹ := by positivity
    rw [← eq t ht, dtheta_series _ hp, mul_eq_zero, or_iff_right (by positivity)]
  have hm := (spectralSeries b x v).inverse_vanishing _ (by norm_num : (0 : ℝ) < 4) he hi
    (fun t ht => ⟨(hz t ht).1, (eq t (hz t ht).1).mp (hz t ht).2⟩)
  intro s hs
  rw [dtheta_series _ hs, hm s hs, mul_zero]

def flatTimes (L : Submodule ℤ V) [DiscreteTopology L] : Set ℝ :=
  {t | 0 < t ∧ Decreases (flatHeat L t)}

/-- The short/long/finite-accumulation trichotomy has no unproved
analytic premise. -/
theorem stationary_of_infinite (hi : (flatTimes L).Infinite) : Stationary L := by
  intro q c s hs
  ext v
  refine torus_zeros L q v hi ?_ s hs
  intro t ht
  have hp : 0 < t := ht.1
  have he := contact_vanish L (show 0 < (4 * t)⁻¹ by positivity)
    ((weak_flat_iff L t).mp ht.2) c
  exact ⟨hp, by rw [he]; rfl⟩

/-- Every full-rank lattice in every finite dimensional Euclidean
space. There is no reflection or crystallographic hypothesis. -/
theorem flat_necessity (hi : (flatTimes L).Infinite) : FlatList L :=
  (stationary_of_infinite L hi).flat

theorem flat_exceptions (h : ¬FlatList L) : (flatTimes L).Finite :=
  by_contra fun hi => h (flat_necessity L hi)
end
end PolarHeat
