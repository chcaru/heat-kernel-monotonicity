/-
Converting the correction in the face derivative to a single weighted sum.
-/
import PolarHeat.AggregateNormal

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff

variable {i j : Fin 9} (h : Data (n := 2) r 2 0 1 f R L)

open Stratum

def mixedTerm (R : ι → Factor V) (q d : V) (i : ι) :=
  (R i).m / 2 * ⟪(R i).a,d⟫ * ⟪(R i).a,totalNormal R q⟫ / ⟪(R i).a,q⟫^2

lemma shift_as_sum (R : ι → Factor V) (q d : V) :
    -shift R q d = ∑ i, mixedTerm R q d i := by
  simp only [shift,linearTerm,mul_sum,← sum_neg_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mixedTerm,totalNormal,inner_sum,real_inner_smul_right,mul_sum,sum_div]
  apply sum_congr rfl
  intro j _
  ring

include h in
lemma Data.total_eq (hs : Simple R) : totalNormal R (point f 1 2) = (3/r) • point f 1 2 := by
  rw [h.two_normals hs]
  change rescale r (f 0) + rescale r (f 1) + (rescale r (f 0) + rescale r (f 2)) = _
  unfold rescale point direction
  module

end
end PolarHeat.ClassicalType
