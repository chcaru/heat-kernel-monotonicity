/-
One label separates the two cumulative probabilities under integer reflection.
-/
import FirstFoot.IndexedCDF

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable (q : IntegerLaw)

theorem cdf_flip (i : ℤ) : q.flip.cdf i = 1 - q.cdf (-1-i) := by
  have hs : HasSum (fun j => if j ≤ -1-i then q.mass j else 0) (q.cdf (-1-i)) := by
    apply Summable.hasSum
    exact (q.probability.summable.indicator (Set.Iic (-1-i))).congr fun j => by
      simp [Set.indicator,Set.mem_Iic]
  rw [cdf,← (Equiv.neg ℤ).tsum_eq (fun j => if j ≤ i then q.flip.mass j else 0)]
  refine ((q.probability.sub hs).congr_fun fun j => ?_).tsum_eq
  simp only [Equiv.neg_apply,flip,neg_neg]
  split_ifs <;> first | omega | ring

def reflectAt (m : ℕ) := q.flip.shift m

theorem reflect_cdf (m : ℕ) (i : ℤ) :
    (q.reflectAt m).cdf i = 1 - q.cdf (m-1-i) := by
  rw [reflectAt,cdf_shift,cdf_flip,show (-1:ℤ)-(i-m)=m-1-i by ring]

theorem reflect_mean (m : ℕ) : (q.reflectAt m).mean = m-q.mean := by
  rw [reflectAt,mean_shift,mean_flip,Int.cast_natCast]
  ring

theorem Full.reflect {p : IntegerLaw} (h : p.Full) (m : ℕ) : (p.reflectAt m).Full :=
  fun i => h (-(i-m))

end IntegerLaw

end
end HeatKernel.FirstFoot
