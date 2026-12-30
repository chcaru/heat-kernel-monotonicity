/-
The complete compactly supported integral in the face formula and its normalized one-sided version agree.
-/
import PolarHeat.NormalizedFaceGaussian
import PolarHeat.ConeEndpoint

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

namespace LocalData
variable (m : LocalData R G q d) {r : ℝ}

def full (t u s : ℝ) :=
  ∫ x, whole R q x * (m.χ x * gaussian R q d u s x *
    m.a.B d u s x * m.a.U G (t-u) x)

theorem full_eq (h : AffineHeat R G q) (hr : 0 < r) (ht : r < t) (s : ℝ) :
    m.full t r s = m.I t r s / mass R q (incident R q) := by
  have he := sector_integral m.flow m.line (m.integrand_fixed h s r ht) (m.I_regular hr ht s).1
  have hn := orbit_pos (R := restricted R q) q
  unfold full
  calc
    _ = (∫ x, whole R q x * m.integrand t s r x) / wholeMass R q := by
      rw [← integral_div]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      simp only [integrand,test,Gauge.kernel,gaussian]
      ring
    _ = _ := by
      rw [he,whole_mass m.flow m.line,mul_div_mul_left _ _ hn.ne']
      rfl

end LocalData

end
end PolarHeat.Stratum
