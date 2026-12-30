/-
After dividing by the positive principal amplitude the coefficient of t converges jointly through two spatial derivatives.
-/
import PolarHeat.SpatialJetRules
import PolarHeat.SpatialJetBound
import PolarHeat.UniqueCoefficient

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace InteriorAt
variable (a : InteriorAt R x G)

def relative (t : ℝ) (z : V) :=
  (a.poly.linear z + t * a.remainder t z) * (a.F 0 z)⁻¹

lemma relative_limit :
    Spatial.Limit x a.relative (fun z => a.poly.linear z * (a.F 0 z)⁻¹) := by
  have hh : Spatial.Limit x a.remainder (a.poly.rest 0) :=
    ⟨atStart_pos.mono (fun _ ht => (a.continuous_remainder ht).contDiffAt),
      (amplitude_slice a.poly.tail.contDiffAt).of_le (by decide),a.tail_value,
      a.tail_gradient,a.tail_hessian⟩
  have hi : a.F 0 x ≠ 0 := by
    rw [a.base.self_of_nhds]
    exact (exp_pos _).ne'
  have hb := Spatial.constant (x := x) (a.poly.first.contDiffAt.of_le (show (2:ℕ∞ω) ≤ ∞ by decide))
  have hu : Spatial.Limit x (fun _ z => (a.F 0 z)⁻¹) (fun z => (a.F 0 z)⁻¹) :=
    Spatial.constant ((a.smooth_zero.contDiffAt.inv hi).of_le (by decide))
  simpa only [zero_mul,add_zero] using! (hb.add ((Spatial.time x).mul hh)).mul hu

end InteriorAt
end
end PolarHeat.Riemann
