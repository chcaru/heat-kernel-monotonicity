/-
The conjugating multiplier is smooth and positive through the zeros of J₀. It gives the exact density identity there too.
-/
import PolarHeat.LogWallSquare
import PolarHeat.IncidentGauge
import PolarHeat.ConeCell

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

theorem Gauge.density (a : Gauge R q) (h : StarFlow R G) :
    ∀ᶠ x in 𝓝 (0:V), jac R (fun i => mult (R i)) (q+x) =
      π^(height R univ) * a.h x ^ 2 * whole R q x := by
  filter_upwards [a.germ,off_near R q] with x ha hx
  rw [ha]
  by_cases hv : Free R q x
  · exact whole_ratio h q x (hx hv)
  unfold Free at hv
  push Not at hv
  obtain ⟨i,hi,he⟩ := hv
  have hz : whole R q x = 0 := prod_eq_zero hi (by rw [he,abs_zero,zero_pow (mult_pos h _).ne'])
  rw [hz,mul_zero]
  refine prod_eq_zero (mem_univ i) ?_
  have hs := mem_inc.mp hi
  rw [Factor.phase,inner_add_right,he,add_zero,hs,abs_zero,zero_pow (mult_pos h _).ne']

end
end PolarHeat.Stratum
