/-
Normalize the rational Gaussian to total mass one on the whole flat at any positive time.
-/
import PolarHeat.WholeGaussianMass

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff

open Harmonic
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}
    {A T : V ≃ₗᵢ[ℝ] V} {u w z : V} {s : ℝ}

open MeasureTheory
variable [MeasurableSpace V] [BorelSpace V] {f : V → ℝ}
    [Finite (stabilizer R q)]

def gaussian (R : ι → Factor V) (q d : V) (u s : ℝ) (x : V) :=
  Y R q d u s x / wholeMass R q

theorem normalized_gaussian (h : StarFlow R G) (e : Line R q d) (ht : 0 < t) (s : ℝ) :
    (∫ x, whole R q x * gaussian R q d t s x) = 1 := by
  have hi : Integrable (fun x => W R q x * Y R q d t s x) := by
    by_contra hh
    have he := cone_gaussian h e ht s
    rw [integral_undef hh] at he
    exact (mass_pos h q (Finset.Subset.refl _)).ne he
  simp only [gaussian,← mul_div_assoc,integral_div,
    sector_integral h e (Y_fixed e t s) hi,cone_gaussian h e ht]
  rw [← whole_mass h e,div_self (whole_mass_pos h e).ne']

end
end PolarHeat.Stratum
