/-
Edge derivative on the actual minimizing segment, including its normalization.
-/
import ClassicalGroups.AngleEdge

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

open Turns Transitions Branches
open scoped Matrix.Norms.L2Operator

variable {i : Fin (m+1)} {t s : ℝ}
def radial (m : ℕ) (T D : ℝ) := (D-1/m)*deriv (K m T) D

theorem at_base (i : Fin (m+1)) (hT : 0 < T) :
    K m T = fun D => (heat i (π^2/T)).val (basePoint m D) := by
  funext D
  rw [K,heat_val,at_edge,show (basePoint m D).1 = 0 by simp [basePoint,Branches.column],
    time_zero (by positivity)]

theorem base_deriv (i : Fin (m+1)) (hT : 0 < T) (D : ℝ) :
    HasDerivAt (K m T) (- (heat i (π^2/T)).G 0 (basePoint m D)) D := by
  rw [at_base i hT]
  have H := d_line (Branches.diff (heat i (π^2/T)).smooth) 0 (-Branches.column 0) D
  simpa only [smul_neg,neg_smul,zero_add,map_neg,basePoint,Family.G,Branches.D] using H

theorem segment_point (i : Fin (m+1)) (D s : ℝ) :
    segment i D s = atPoint i (basePoint m D+(s-1) • direction i D).2 := by
  apply Subtype.ext
  change NormedSpace.exp (s • generator (angles i D)) =
    point (angle i (basePoint m D+(s-1) • direction i D).2)
  rw [← generator_smul,exponential]
  congr 1
  change s • angles i D = Transitions.lift i 1 + Branches.center
    ((-D) • ei 0+(s-1) • ((-D) • ei 0-ei i))
  rw [sub_eq_add_neg ((-D) • ei 0),← neg_one_smul ℝ (ei i),
    center_add,center_mul,center_mul,center_add,center_mul,center_mul,center_ei,center_ei]
  unfold angles
  module

theorem equal_spokes (F : Family (m+1)) (hi : i ≠ 0) (D : ℝ) :
    F.G 0 (basePoint m D)+m*F.G i (basePoint m D) = 0 := by
  have H := F.sum_G (basePoint m D)
  rw [Fin.sum_univ_succ,sum_congr rfl (g := fun _ => F.G i (basePoint m D))
    (fun j _ => F.G_equal (by simp [basePoint,Branches.column,ei,hi])),sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at H
  exact H


theorem radial_deriv (hm : 0 < m) (hT : 0 < T) (hi : i ≠ 0) (D : ℝ) :
    HasDerivAt (fun s => Weyl.density (π^2/T) (segment i D s)) (radial m T D) 1 := by
  let F := heat i (π^2/T)
  have h : (fun s => Weyl.density (π^2/T) (segment i D s)) =
      (fun x : ℝ => F.val (basePoint m D+x • direction i D)) ∘ (fun s => s-1) := by
    funext s
    simp only [Function.comp_apply,F,heat_val,segment_point]
    rw [show (basePoint m D+(s-1) • direction i D).1 = 0 by
      simp [basePoint,direction,Branches.column],time_zero (by positivity)]
  rw [h]
  have hd := D_line F.smooth (basePoint m D) (direction i D)
  have hs := (hasDerivAt_id' (1:ℝ)).sub_const 1
  rw [← sub_self (1:ℝ)] at hd
  have he := hd.scomp (h := fun s => s-1) 1 hs
  have hv : radial m T D = Branches.D (direction i D) F.val (basePoint m D) := by
    rw [radial,(base_deriv i hT D).deriv,direction,Branches.D,map_sub]
    change (D-1/m)*(-F.G 0 (basePoint m D)) =
      fderiv ℝ F.val (basePoint m D) ((-D) • Branches.column 0)-F.G i (basePoint m D)
    rw [map_smul,smul_eq_mul]
    change _ = -D*F.G 0 (basePoint m D) - _
    field_simp
    linarith only [equal_spokes F hi D]
  rw [hv]
  simpa only [one_smul] using he
end
end HeatKernel.FirstFoot.Layer
