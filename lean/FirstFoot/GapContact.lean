/-
Strict comparison at a tie. One earlier source with smaller displacement suffices.
-/
import FirstFoot.GapComparison
import FirstFoot.Response

open Finset Real Filter Set
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace GapOrder

theorem stiffness_strict : StrictAntiOn stiffness (Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t => -curvature t)
    (convex_Ioi _) (fun x hx => (stiffness_deriv hx).continuousAt.continuousWithinAt)
    (fun t ht => (stiffness_deriv (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  have hp : 0 < t := interior_subset ht
  exact neg_neg_of_pos (mul_pos (force_pos hp) (by positivity))

theorem strict_drop {x y a : ℝ} (hx : 0 < x) (hxy : x < y) (ha : 0 < a) :
    force y-force (y+a) < force x-force (x+a) := by
  have h (t) (ht : 0 < t) :
      HasDerivAt (fun u => force u-force (u+a)) (-stiffness t - -stiffness (t+a)) t :=
    (force_deriv ht).fun_sub ((force_deriv (add_pos ht ha)).comp_add_const t a)
  have hm : StrictAntiOn (fun t => force t-force (t+a)) (Ioi 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg
      (f' := fun t => -stiffness t - -stiffness (t+a)) (convex_Ioi _)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht' : 0 < t := interior_subset ht
    exact sub_neg.mpr (neg_lt_neg (stiffness_strict ht' (add_pos ht' ha)
      (lt_add_of_pos_right _ ha)))
  exact hm hx (hx.trans hxy) hxy

variable {X Y F G : ℤ → ℝ} {i j k : ℤ}

theorem strict_before (hx : StrictMono X) (hij : i < j) (hk : k < i)
    (hi : step X Y k < step X Y i) (hji : step X Y j = step X Y i) :
    kick X Y j k < kick X Y i k := by
  have he (l : ℤ) : X l-X k+(step X Y l-step X Y k) = Y l-Y k := by unfold step; ring
  have h := strict_drop (sub_pos.mpr (hx hk)) (sub_lt_sub_right (hx hij) (X k))
    (sub_pos.mpr hi)
  have he' := he j
  rw [hji] at he'
  rw [he',he] at h
  unfold kick
  rw [← neg_sub (Y j) (Y k),← neg_sub (X j) (X k),← neg_sub (Y i) (Y k),
    ← neg_sub (X i) (X k),force_neg,force_neg,force_neg,force_neg]
  linarith only [h]

theorem contact (hx : StrictMono X) (hy : StrictMono Y) (hf : ForceLaw X F) (hg : ForceLaw Y G)
    (hij : i < j) (hm : Monotone (step X Y)) (he : step X Y j = step X Y i)
    (hk : k < i) (hk' : step X Y k < step X Y i) :
    0 < step F G i-step F G j := by
  have hs (l : ℤ) : HasSum (kick X Y l) (step F G l) := (hg l).sub (hf l)
  refine sub_pos.mpr (hasSum_lt ?_ (strict_before hx hij hk hk' he) (hs j) (hs i))
  intro l
  rcases lt_or_ge l i with h|h
  · exact before hx hy hij h (hm h.le) he.le
  rcases lt_or_ge j l with h'|h'
  · exact after hx hy hij h' (hm h'.le) he.le
  · exact inside hx hy h h' ((hm h').trans he.le) (he.le.trans (hm h))

end GapOrder

end
end HeatKernel.FirstFoot
