/-
The whole-flat normalization constant is the same orbit multiple as the integral.
-/
import PolarHeat.IncidentIntegrand
import PolarHeat.WholeIntegral
import PolarHeat.ConeScaling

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

def wholeMass (R : ι → Factor V) (q : V) := ∫ x, whole R q x * bell x

lemma whole_mass (h : StarFlow R G) (e : Line R q d) :
    wholeMass R q = #(images R q) * mass R q (incident R q) :=
  sector_integral h e (f := bell) (fun _ _ => by simp [bell]) (gauss_int R q _)

lemma whole_mass_pos (h : StarFlow R G) (e : Line R q d) : 0 < wholeMass R q := by
  rw [whole_mass h e]
  exact mul_pos (orbit_pos (R := restricted R q) q) (mass_pos h q (Finset.Subset.refl _))

omit [Finite (stabilizer R q)] in
lemma cone_gaussian (h : StarFlow R G) (e : Line R q d) (ht : 0 < t) (s : ℝ) :
    (∫ x, W R q x * Y R q d t s x) = mass R q (incident R q) := by
  rw [translate_scale _ (s • d) (sqrt_pos.mpr ht)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp only; rw [← mul_assoc,W_sqrt h e ht]

end
end PolarHeat.Stratum
