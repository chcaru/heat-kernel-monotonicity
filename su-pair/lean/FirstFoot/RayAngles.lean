/-
The two limiting angles and the pointwise limit of the finite lifts.
-/
import FirstFoot.RayWindow

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

def winding (U : ℤ → ℝ) (d t : ℝ) (n : ℕ) (x : ℝ) :=
  atom (π-t) (d-x) + ∑ j ∈ range n, step U x t j

def lift (U : ℤ → ℝ) (d x t : ℝ) := atom (π-t) (d-x) + phase U x t

variable {U : ℤ → ℝ} {t : ℝ}

theorem atom_cont (ht : t ∈ Heights) : Continuous (atom t) :=
  continuous_iff_continuousAt.mpr fun y => (Atom.deriv ht y).continuousAt

theorem winding_cont (ht : t ∈ Heights) (U : ℤ → ℝ) (d : ℝ) (n : ℕ) :
    Continuous (winding U d t n) := by
  unfold winding step rightArg leftArg
  refine ((atom_cont (supplement ht)).comp (continuous_const.sub continuous_id)).add ?_
  exact continuous_finsetSum _ fun i _ =>
    ((atom_cont ht).comp (continuous_id.sub continuous_const)).add
      ((atom_cont ht).comp (continuous_const.sub continuous_id)).neg

theorem bot_sub (y : ℝ) : Tendsto (fun x : ℝ => x-y) atBot atBot := by
  simpa only [sub_eq_add_neg,id] using tendsto_atBot_add_const_right _ (-y)
    (tendsto_id : Tendsto (fun x : ℝ => x) atBot atBot)

theorem top_sub (y : ℝ) : Tendsto (fun x : ℝ => x-y) atTop atTop := by
  simpa only [sub_eq_add_neg,id] using tendsto_atTop_add_const_right _ (-y)
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)

theorem sub_bot (y : ℝ) : Tendsto (fun x : ℝ => y-x) atBot atTop := by
  simpa only [sub_eq_add_neg,add_comm] using
    tendsto_atTop_add_const_right _ y (tendsto_neg_atBot_atTop)

theorem sub_top (y : ℝ) : Tendsto (fun x : ℝ => y-x) atTop atBot := by
  simpa only [sub_eq_add_neg,add_comm] using
    tendsto_atBot_add_const_right _ y (tendsto_neg_atTop_atBot)

theorem winding_left (ht : t ∈ Heights) (U : ℤ → ℝ) (d : ℝ) (n : ℕ) :
    Tendsto (winding U d t n) atBot (𝓝 (angle t (-(n:ℤ)-1))) := by
  have h (j : ℕ) : Tendsto (fun x => step U x t j) atBot (𝓝 (0 + -t)) :=
    ((Atom.left ht).comp (bot_sub _)).add ((Atom.right ht).comp (sub_bot _)).neg
  have he := ((Atom.right (supplement ht)).comp (sub_bot d)).add
    (tendsto_finsetSum (range n) fun j _ => h j)
  rw [show angle t (-(n:ℤ)-1) = π-t + ∑ _j ∈ range n, (0 + -t) by
    simp [angle,show -(n:ℤ)-1 < 0 by omega]
    ring]
  exact he

theorem winding_right (ht : t ∈ Heights) (U : ℤ → ℝ) (d : ℝ) (n : ℕ) :
    Tendsto (winding U d t n) atTop (𝓝 (angle t n)) := by
  have h (j : ℕ) : Tendsto (fun x => step U x t j) atTop (𝓝 (t + -0)) :=
    ((Atom.right ht).comp (top_sub _)).add ((Atom.left ht).comp (sub_top _)).neg
  have he := ((Atom.left (supplement ht)).comp (sub_top d)).add
    (tendsto_finsetSum (range n) fun j _ => h j)
  rw [show angle t n = 0 + ∑ _j ∈ range n, (t + -0) by simp [angle]]
  exact he

theorem Tails.root_limit (h : Tails U) (c : ℝ) :
    Tendsto (fun n => root (trunc U c n) c) atTop (𝓝 (root (h.law c) c)) := by
  have ho := h.one c
  have hz : 0 < (h.law c).mass 0 := (h.active c).mass_zero
  have he := ((h.active c).conv.entries 0).div ((h.active c).conv.entries 1) ho.ne'
  exact (he.log (div_pos hz ho).ne').const_add c

theorem Tails.winding_limit (h : Tails U) (ht : t ∈ Heights) (c x : ℝ) :
    Tendsto (fun n => winding U (root (trunc U c n) c) t n x) atTop
      (𝓝 (lift U (root (h.law c) c) x t)) :=
  ((atom_cont (supplement ht)).continuousAt.tendsto.comp
    ((h.root_limit c).sub_const x)).add (h.steps x ht).tendsto_sum_nat

end RayCount

end
end HeatKernel.FirstFoot
