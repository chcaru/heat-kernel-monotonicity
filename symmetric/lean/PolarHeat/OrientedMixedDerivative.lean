/-
The oriented mixed logarithmic derivative and the sign of its wall correction.
-/
import PolarHeat.OrientedFaceProducts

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

namespace Chamber

variable {γ : ι → V}

namespace AtFace
variable (h : AtFace R γ q)
include h

theorem mixed (d v : V) :
    mixedLog R q d v = deriv (fun u : ℝ => deriv (fun s : ℝ =>
      log (F R γ q (q + u • v + s • d))) 0) 0 := by
  unfold mixedLog
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(translated q v).eventually h.first_product.eventually_nhds] with u hu
  exact Filter.EventuallyEq.deriv_eq (((translated _ d).eventually hu).mono fun _ hw =>
    congrArg log hw)

theorem shifted (d : V) : shift R q d =
    ∑ i ∈ univ.filter (fun i => ⟪γ i,q⟫ = 1), (R i).m *
      deriv (fun u : ℝ => deriv (fun s : ℝ =>
        log (F R γ q (q + u • γ i + s • d))) 0) 0 := by
  rw [mixed_shift,h.one]
  refine sum_congr rfl fun i hi => ?_
  have he := (mem_filter.mp hi).2
  rw [← h.mixed]
  rcases h.sign i with e|e
  · rw [e] at he
    rw [he,e,mul_one]
  rw [e,inner_neg_left] at he
  have hv : ⟪(R i).a,q⟫ = -1 := by linarith
  rw [hv,e,mixed_eq,mixed_eq]
  simp [Face.linearTerm,neg_div]

end AtFace

end Chamber
end
end PolarHeat.Stratum
