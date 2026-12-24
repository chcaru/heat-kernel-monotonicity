/-
Only the first two rows can survive a first or second derivative.
-/
import FirstFoot.WrStack

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

variable {n : ℕ}

theorem first_order (p : Bank (n+1)) :
    step 1 (minor p) (consecutive (n+1)) = minor p (top n (n+1)) := by
  rw [step,Fin.sum_univ_succ,sum_eq_zero]
  · rw [cons_top,shift_top,add_zero]
  intro i _
  apply vanishing (i := i.succ) (j := i.castSucc) _ _ _
    (by intro e; have h := congrArg Fin.val e; simp only [Fin.val_castSucc,Fin.val_succ] at h; omega)
  simp only [consecutive,Fin.val_castSucc,Fin.val_succ]
  omega

theorem second_order (p : Bank (n+2)) :
    step 2 (minor p) (consecutive (n+2)) =
      minor p (top (n+1) (n+3)) - minor p (pair n (n+2) (n+1)) := by
  rw [step,Fin.sum_univ_succ,Fin.sum_univ_succ,sum_eq_zero]
  · rw [cons_top,shift_top,top_pair (a := n+1),shift_pair,add_zero,sub_eq_add_neg]
    congr 1
    rw [minor,minor,pair_eq,pair_eq,alternate]
  intro i _
  apply vanishing (i := i.succ.succ) (j := i.castSucc.castSucc) _ _ _
    (by intro e; have h := congrArg Fin.val e; simp only [Fin.val_castSucc,Fin.val_succ] at h; omega)
  simp only [consecutive,Fin.val_castSucc,Fin.val_succ]
  omega

/-- Vary all rows by the first shift. Duplicate rows stay equal, so
all terms from differentiating a vanishing minor cancel in the sum. -/
theorem first_vanishing (p : Bank n) (w : Orders n) (d : ℕ) {i j : Fin n}
    (h : j ≠ i) (he : w j = w i+d) : step 1 (minor p) (shift d w i) = 0 := by
  let q (x : ℝ) (k : ℕ) := p k + x • p (k+1)
  have h0 : q 0 = p := by funext k; simp [q]
  have hq : Horizontal (fun x => minor (q x)) 0 := by
    apply minor_x
    intro k
    rw [h0]
    simpa only [q,one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (p (k+1))).const_add (p k)
  have hd := hq (shift d w i)
  simp only [h0] at hd
  exact Jets.Spatial.same hd (hasDerivAt_const 0 0) fun x => vanishing (q x) w d h he

theorem twice_first (p : Bank (n+1)) :
    step 1 (step 1 (minor p)) (consecutive (n+1)) =
      step 1 (minor p) (top n (n+1)) := by
  rw [step,Fin.sum_univ_succ,sum_eq_zero]
  · rw [cons_top,shift_top,add_zero]
  intro i _
  apply first_vanishing (i := i.succ) (j := i.castSucc) _ _ _
    (by intro e; have h := congrArg Fin.val e; simp only [Fin.val_castSucc,Fin.val_succ] at h; omega)
  simp only [consecutive,Fin.val_castSucc,Fin.val_succ]
  omega

theorem twice (p : Bank (n+2)) :
    step 1 (step 1 (minor p)) (consecutive (n+2)) =
      minor p (top (n+1) (n+3)) + minor p (pair n (n+2) (n+1)) := by
  rw [twice_first,step,Fin.sum_univ_succ,Fin.sum_univ_succ,sum_eq_zero]
  · rw [shift_top,top_pair (a := n+2),shift_pair,add_zero]
  intro i _
  apply vanishing (i := i.succ.succ) (j := i.castSucc.succ) _ _ _
    (by intro e; have h := congrArg Fin.val e; simp only [Fin.val_castSucc,Fin.val_succ] at h; omega)
  simp only [top_succ,consecutive,Fin.val_castSucc,Fin.val_succ]
  omega

theorem cancellation (p : Bank (n+1)) :
    step 1 (step 1 (minor p)) (consecutive (n+1)) +
      step 2 (minor p) (consecutive (n+1)) = 2*minor p (top n (n+2)) := by
  cases n with
  | zero =>
    rw [twice_first,step,step,Fin.sum_univ_one,Fin.sum_univ_one,cons_top,shift_top,shift_top,
      two_mul]
  | succ n =>
    rw [twice,second_order]
    ring

end Wronskians

end
end HeatKernel.FirstFoot
