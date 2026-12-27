/-
The lift spans all real levels when neighboring logarithmic radii stay a bounded distance apart.
-/
import FirstFoot.RayEnds

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

variable {n : ℕ} {X U : ℤ → ℝ} {T t : ℝ}

def previous (U : ℤ → ℝ) (i : ℤ) := U (i-1)

theorem Tails.previous_sum (h : Tails U) (x : ℝ) (ht : t ∈ Heights) :
    HasSum (angleTerm (previous U) x t) (phase U x t + t) := by
  refine (((Equiv.subRight (1:ℤ)).hasSum_iff.mpr (h.terms x ht)).add
    (hasSum_ite_eq (1:ℤ) t)).congr_fun fun i => ?_
  simp only [angleTerm,previous,Function.comp_apply,Equiv.subRight_apply]
  split_ifs <;> first | omega | ring

theorem Tails.rise (h : Tails U) {b : ℝ} (hb : ∀ i, U i ≤ U (i-1)+b) (x : ℝ)
    (ht : t ∈ Heights) : phase U x t + t ≤ phase U (x+b) t := by
  refine hasSum_le ?_ (h.previous_sum x ht) (h.terms (x+b) ht)
  intro i
  unfold angleTerm previous
  exact sub_le_sub ((Atom.strict ht).monotone (by linarith only [hb i])) le_rfl

theorem unbounded {f : ℝ → ℝ} {b : ℝ} (ht : 0 < t) (h : ∀ x, f x + t ≤ f (x+b)) (v : ℝ) :
    ∃ x y : ℝ, f x < v ∧ v < f y := by
  obtain ⟨k,hk⟩ := exists_nat_gt (|v-f 0| / t)
  have ha := abs_lt.mp ((div_lt_iff₀ ht).mp hk)
  have hu (i : ℕ) : ∃ x y : ℝ, f x + i*t ≤ f 0 ∧ f 0 + i*t ≤ f y := by
    induction i with
    | zero => exact ⟨0,0,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨x,y,hx,hy⟩ := ih
      have hd := h (x-b)
      rw [sub_add_cancel] at hd
      refine ⟨x-b,y+b,?_,?_⟩ <;> push_cast <;> linarith only [hx,hy,hd,h y]
  obtain ⟨x,y,hx,hy⟩ := hu k
  exact ⟨x,y,by linarith only [ha.1,hx],by linarith only [ha.2,hy]⟩

theorem Tails.span (h : Tails U) {b : ℝ} (hb : ∀ i, U i ≤ U (i-1)+b) (d : ℝ)
    (ht : t ∈ Heights) (v : ℝ) : ∃ x y : ℝ, lift U d x t < v ∧ v < lift U d y t := by
  have hu := unbounded (f := fun x => phase U x t) ht.1 (fun x => h.rise hb x ht)
  obtain ⟨x,_,hx,_⟩ := hu (v-π)
  obtain ⟨_,y,_,hy⟩ := hu v
  refine ⟨x,y,?_,?_⟩
  · unfold lift
    linarith only [hx,atom_lt (supplement ht) (d-x),ht.1]
  unfold lift
  linarith only [hy,atom_pos (π-t) (d-y)]

theorem Gaps.width (hg : Gaps X U) (hr : PeriodRow n T X) :
    ∀ i, U i ≤ U (i-1)+2*T := by
  intro i
  have hn := hr.degree
  have he := hr.strict.monotone (show i ≤ i-1-1+n by omega)
  rw [hr.shift] at he
  linarith only [he,(hg i).2,(hg (i-1)).1]

end RayCount

end
end HeatKernel.FirstFoot
