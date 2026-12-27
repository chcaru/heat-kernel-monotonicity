/-
Laplace expansion for both signs and arbitrary lists of spatial orders.
-/
import FirstFoot.GaussBlock

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {m : ℕ} {t : ℝ}

def minorAt (w : Orders m) (f : Heat m) (t x : ℝ) := det (table w f t x)

theorem expand (w : Orders (m+1)) {f : Heat m} {σ r : ℕ} {y : ℝ}
    (h : HasLower f σ y r) (t x : ℝ) :
    minorAt w (prepend f σ y r) t x = ∑ j,
      (-1:ℝ)^j.val * pureColumn σ y t x r (w j) *
        minorAt (w ∘ j.succAbove) f t x := by
  rw [minorAt,remove_x w h,det,Matrix.det_succ_row_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply,first]
  rfl

theorem common_rep (ht : 0 < t) (w : Orders m) :
    Represents (fun σ _ x => minorAt w (common m σ) t x) := by
  induction m with
  | zero =>
    simpa only [minorAt,det,Matrix.det_isEmpty] using Represents.one
  | succ m ih =>
    simp only [extend_common m,expand w (common_lower m _)]
    refine Represents.sum univ
      (fun j σ _ x => (-1:ℝ)^j.val * pureColumn σ 0 t x m (w j) *
        minorAt (w ∘ j.succAbove) (common m σ) t x) fun j => ?_
    have hh := ((pure_rep m (w j) ht).fixed 0).scale ((-1:ℝ)^j.val)
    simp only [zero_mul,neg_zero,exp_zero,one_mul] at hh
    exact hh.mul (ih _)

theorem bank_rep (m r : ℕ) (ht : 0 < t) (w : Orders (m+r)) :
    Represents (fun σ y x => exp (-(r*y*x))*minorAt w (bank m σ y r) t x) := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,neg_zero,exp_zero,one_mul]
    exact common_rep ht w
  | succ r ih =>
    have h (j : Fin (m+r+1)) := ((pure_rep r (w j) ht).scale ((-1:ℝ)^j.val)).mul
      (ih (w ∘ j.succAbove))
    have hh := Represents.sum univ _ h
    convert hh using 1
    funext σ y x
    rw [bank,expand w (has_lower _ _ _ _),mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_succ,show -(((r:ℝ)+1)*y*x) = -(y*x)+-(r*y*x) by ring,exp_add]
    ring

theorem expansion (m r : ℕ) (ht : 0 < t) :
    ∃ A : Series, ∀ σ y x,
      (bank m σ y r).eval t x = exp (r*y*x)*value 0 (signed σ (A.f y)) x := by
  obtain ⟨A,ha⟩ := bank_rep m r ht (consecutive (m+r))
  refine ⟨A,fun σ y x => ?_⟩
  rw [← ha,trace_eval]
  dsimp only [minorAt]
  rw [← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  rfl

end Gaussian

end
end HeatKernel.FirstFoot
