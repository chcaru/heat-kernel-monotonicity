/-
Exponential control off the unit lifts throughout a fixed disk in the edge variable.
-/
import ClassicalGroups.ColdOpen

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

theorem split_bound {v : Fin (m+1) → ℤ} (hc : 3 ≤ cost v)
    (h : ‖s‖ ≤ 2/5) (W : Window (m+1) (T/2)) :
    ‖(splitJet v T s).det‖ ≤ exp (↑(m+1:ℕ)+2*T/5*cost v+T/16*cost v) := by
  have ht : 0 < T := by linarith [W.pos]
  have hu : ‖(T:ℂ)‖ ≤ 2*(T/2) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht];linarith
  refine (det_bound _).trans ?_
  rw [exp_add _ (_*cost _),show T/16*cost v =
    ∑ j, T/2/8*(v j:ℝ)^2 by rw [cost,← mul_sum];ring,exp_sum,
    Fin.prod_univ_succ,Fin.prod_univ_succ,← mul_assoc]
  refine mul_le_mul ?_ (prod_le_prod (fun i _ => by positivity) ?_)
    (by positivity) (by positivity)
  · simp only [splitJet,Matrix.of_apply,if_true,norm_mul,← sum_mul]
    refine (mul_le_mul (polynomial_bound h (v 0) W)
      (exponential_bound hc h ht) (norm_nonneg _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,← exp_add]
    congr 1
    ring
  intro i _
  simp only [splitJet,Matrix.of_apply,Fin.succ_ne_zero,if_false]
  exact col_bound (by have := width_index i.succ;omega) W.pos W.rank hu

theorem weight_bound (v : Slice m) (hc : 3 ≤ cost v.val)
    (h : ‖s‖ ≤ 2/5) (W : Window (m+1) (T/2)) :
    ‖weight T v s‖ ≤ exp (-T/2) * exp (-cost v.val) := by
  rw [weight,norm_mul,Complex.norm_exp,← exp_add]
  refine (mul_le_mul_of_nonneg_left (split_bound hc h W) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.sub_re,Complex.one_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  have ht : 64 ≤ T := by linarith [W.large]
  linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hc),hc,ht,W.rank]

def primary (m : ℕ) (T : ℝ) (s : ℂ) := ∑ i : Fin (m+1), weight T (unitLift i) s
def bankC (m : ℕ) (T : ℝ) (s : ℂ) := ∑' v : Slice m, weight T v s

theorem bank_bound (W : Window (m+1) (T/2)) :
    AnalyticBound (fun s => bankC m T s - primary m T s) 0 (2/5) (exp (-T/4)) := by
  have hw := W.mono (by linarith [W.pos] : T/2 ≤ T)
  have h := remainder (weight T) (univ.map ⟨unitLift,inj_lift⟩) Subtype.val
    Subtype.val_injective hw (a := 0) (r := 2/5) (weight_diff T) (fun v hv _ hs =>
      weight_bound v (by
        by_contra! he
        obtain ⟨i,hi⟩ := short_one v (by norm_num;linarith)
        exact hv (mem_map.mpr ⟨i,mem_univ _,hi.symm⟩)) (by simpa using (Metric.mem_ball.mp hs).le) W)
  simp only [sum_map,Function.Embedding.coeFn_mk] at h
  exact h


theorem bank_real (m : ℕ) (T D : ℝ) : (signedBank m T D:ℂ) = (-1:ℂ)^m * bankC m T D := by
  have hd (v : Slice m) : ((openJets v.val T D).det:ℂ) = (splitJet v.val T D).det := by
    refine (RingHom.map_det Complex.ofRealHom (openJets v.val T D)).trans ?_
    congr 1
    ext i j : 1
    by_cases h : j = 0 <;> simp [h,openJets,splitJet,EdgeJets.column,B,Complex.ofReal_exp]
  simp only [signedBank,bank,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_tsum,Complex.ofReal_exp,bankC,mul_assoc,← tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [weight,← mul_assoc (Complex.exp _),← Complex.exp_add,hd]
  ring_nf
end
end HeatKernel.FirstFoot.Cold
