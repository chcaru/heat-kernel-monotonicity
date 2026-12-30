/-
The mixed derivative of the actual logarithm and the sign accounting for either orientation of a unit wall.
-/
import PolarHeat.LogProductIdentity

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
variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

def mixedLog (R : ι → Factor V) (q d v : V) :=
  deriv (fun u : ℝ => deriv (fun s : ℝ => log (faceF R q (q + u • v + s • d))) 0) 0

lemma translated (x v : V) : Tendsto (fun u : ℝ => x+u • v) (𝓝 0) (𝓝 x) := by
  simpa using! (show Continuous (fun u : ℝ => x+u • v) by fun_prop).tendsto 0

theorem mixed_eq (R : ι → Factor V) (q d v : V) :
    mixedLog R q d v = Face.linearTerm R q d v := by
  rw [mixedLog,← log_mixed]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(translated q v).eventually (faceF_near R q).eventually_nhds] with u hu
  exact Filter.EventuallyEq.deriv_eq (((translated _ d).eventually hu).mono fun _ hw => hw.2)

theorem mixed_shift (R : ι → Factor V) (q d : V) :
    shift R q d = ∑ i ∈ walls R q, (R i).m * ⟪(R i).a,q⟫ * mixedLog R q d (R i).a := by
  simp only [mixed_eq,shift]

end
end PolarHeat.Stratum
