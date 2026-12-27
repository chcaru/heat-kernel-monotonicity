/-
The first-moment balance of all three labels at zero total.
-/
import FirstFoot.ConditionalMeans
import FirstFoot.RestrictedSum

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open IntegerLaw

namespace TripleLaw

variable (q : TripleLaw)

def total : IntegerLaw := q.R.plus (q.H.plus q.V)

def prob := q.total.mass 0

theorem pos : 0 < q.prob := zero_plus q.r0 (zero_plus q.h0 q.v0)

theorem hitH : q.H.hit (q.V.plus q.R) = q.prob := by
  rw [← hit_plus,hit_swap]
  rfl

theorem hitV : q.V.hit (q.H.plus q.R) = q.prob := by
  rw [← hit_plus,plus_swap q.V,hit_swap]
  rfl

theorem balance :
    q.R.restricted (q.H.plus q.V) =
      -q.prob * ((q.conditionalH.mean-1)+(q.conditionalV.mean-1)) := by
  unfold conditionalH conditionalV
  rw [mean_shift,mean_shift,Int.cast_one,add_sub_cancel_right,add_sub_cancel_right,
    mean_given,mean_given,hitH,hitV,restricted_flip,restricted_plus]
  have hp := q.pos
  field_simp

end TripleLaw

end
end HeatKernel.FirstFoot
