/-
Conditional first moments as a sum over the factors from both tails.
-/
import FirstFoot.OmitFactor
import FirstFoot.PairedTails

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open IntegerLaw

def joinTails {α : Type*} (u v : ℕ → α) (i : ℤ) :=
  if 0 < i then u (i-1).toNat else v (-i).toNat

theorem join_pos {α : Type*} (u v : ℕ → α) (j : ℕ) : joinTails u v (j+1) = u j := by
  simp [joinTails]

theorem join_neg {α : Type*} (u v : ℕ → α) (j : ℕ) : joinTails u v (-(j:ℤ)) = v j := by
  simp [joinTails]

theorem cases_label (P : ℤ → Prop) (hu : ∀ j : ℕ, P (j+1)) (hv : ∀ j : ℕ, P (-(j:ℤ))) (i : ℤ) :
    P i := by
  rcases lt_or_ge 0 i with hi|hi
  · simpa only [show ((i-1).toNat:ℤ)+1 = i by omega] using hu (i-1).toNat
  simpa only [show -((-i).toNat:ℤ) = i by omega] using hv (-i).toNat

theorem both_tails {f : ℤ → ℝ} (hr : Summable fun j : ℕ => f (j+1))
    (hl : Summable fun j : ℕ => f (-(j:ℤ))) : Summable f := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨(summable_nat_add_iff 1).mp ?_,hl⟩
  simpa using hr

namespace IntegerLaw.Active

variable {u v : ℕ → IntegerLaw} (hu : Active u) (hv : Active v)

def rest : ℤ → IntegerLaw :=
  joinTails (fun j => (v j).plus (((hu.plus hv).omit j).law))
    (fun j => (u j).plus (((hu.plus hv).omit j).law))

theorem remove (i : ℤ) :
    (hu.plus hv).law = (joinTails u v i).plus (hu.rest hv i) := by
  refine cases_label (fun i => (hu.plus hv).law = (joinTails u v i).plus (hu.rest hv i))
    (fun j => ?_) (fun j => ?_) i
  · dsimp only [rest]
    rw [join_pos,join_pos,(hu.plus hv).take_out j,plus_assoc]
  dsimp only [rest]
  rw [join_neg,join_neg,(hu.plus hv).take_out j,plus_assoc,plus_left_comm]

def marked (q : IntegerLaw) (i : ℤ) :=
  (joinTails u v i).restricted (q.plus (hu.rest hv i))

theorem marked_sum (q : IntegerLaw) :
    HasSum (hu.marked hv q) ((hu.plus hv).law.restricted q) := by
  have hc : Summable fun i => (joinTails u v i).size := by
    apply both_tails
    · simpa only [join_pos] using hu.cost
    simpa only [join_neg] using hv.cost
  have hs : Summable (hu.marked hv q) := by
    refine Summable.of_norm_bounded hc fun i => ?_
    rw [Real.norm_eq_abs]
    exact restricted_bound _ _
  have he := (hu.plus hv).restrict_sum q
  have he' : ∑' i, hu.marked hv q i = (hu.plus hv).law.restricted q := by
    refine (paired_series hs.hasSum).unique (he.congr_fun fun j => ?_)
    simp only [marked,rest,join_pos,join_neg,restricted_plus]
    rw [plus_left_comm (v j) q,plus_left_comm (u j) q]
  rw [← he']
  exact hs.hasSum

end IntegerLaw.Active

end
end HeatKernel.FirstFoot
