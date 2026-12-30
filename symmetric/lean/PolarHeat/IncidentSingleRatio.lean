/-
Away from zeros the two density factors reproduce exactly one sine in the original units.
-/
import PolarHeat.LogarithmicPart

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

omit [FiniteDimensional ℝ V] in
theorem single_ratio {a : V} (hx : ¬inc (q+x) a) :
    π * exp (logPart q x a) * (if inc q a then |⟪a,x⟫| else 1) =
      |sin (π * ⟪a,q+x⟫)| := by
  have hp : 0 < |sin (π*⟪a,q+x⟫)| := abs_pos.mpr hx
  rw [logPart_off hx,exp_sub,exp_sub,exp_log pi_pos,← log_abs,exp_log hp]
  split
  · rename_i h
    have hn : ⟪a,x⟫ ≠ 0 := by
      intro he
      apply hx
      rw [inc,inner_add_right,he,add_zero]
      exact h
    rw [← log_abs,exp_log (abs_pos.mpr hn)]
    field_simp
  rw [exp_zero,div_one,mul_one,mul_div_cancel₀ _ pi_ne_zero]

end
end PolarHeat.Stratum
