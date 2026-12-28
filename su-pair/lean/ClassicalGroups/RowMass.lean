/-
Summable majorant for all shifted columns with a constant independent of the degree.
-/
import ClassicalGroups.TiltedDeterminant

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def budget (m : ℕ) (v : Fin (m+1) → ℤ) := ∏ j, share m (v j)

theorem budget_nn (v : Fin (m+1) → ℤ) : 0 ≤ budget m v :=
  prod_nonneg fun _ _ => share_nn _ _

theorem budget_sum (m : ℕ) :
    HasSum (budget m) ((1+6/m*theta)^(m+1)) := by
  have h : HasSum (share m) (1+6/m*theta) :=
    (hasSum_ite_eq 0 (1:ℝ)).add (one_gauss.mul_left (6/(m:ℝ)))
  unfold budget
  simpa using Lattice.independent (n:=m+1) (fun _ => h)

theorem mass_le (hm : 0 < m) : (1+6/m*theta)^(m+1) ≤ exp 36 := by
  have he : theta ≤ exp 1 := by simpa using EarlyPeak.theta_bound 1
  have hx : 0 ≤ theta := one_gauss.nonneg (fun k => (exp_pos _).le)
  have ha : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh : 1+6/m*theta ≤ exp (6/m*theta) := by rw [add_comm];exact add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) hh (m+1)).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  field_simp
  nlinarith [exp_one_lt_d9]

theorem save_one (w : Range m T z) (v : Slice m) :
    ∏ j, portion m T (v.val j) ≤ m^4 * W m T := by
  obtain ⟨i,hi⟩ : ∃ i, v.val i ≠ 0 := by
    by_contra! hh
    have he := v.property
    simp [hh] at he
  have hh := prod_le_prod_of_subset_of_le_one
    (f:=fun j => portion m T (v.val j)) (s:={i}) (t:=univ) (subset_univ _)
    (fun _ _ => portion_nn w.toScale _) (fun _ _ _ => portion_le w _)
  simpa only [prod_singleton,show portion m T (v.val i) = m^4*W m T from if_neg hi] using hh

theorem high_energy (w : Range m T z) (hh : tilt m + 1 ≤ m/3)
    (v : Slice m) (hv : ∀ i, v ≠ unitLift i) (q : ℕ) :
    |piece v T (q+m)| ≤ 14^q * (W m T / m^2) * budget m v.val := by
  have hm := w.rank
  have hl : 3 ≤ cost v.val := by
    by_contra! h
    obtain ⟨i,hi⟩ := short_one v (by norm_num;linarith)
    exact hv i hi
  have ht : (m:ℝ)^6 ≤ exp (tilt m * cost v.val) := by
    have he : (m:ℝ)^6 = exp (↑(6:ℕ)*log m) := by rw [exp_nat_mul,exp_log (by positivity)]
    rw [he,exp_le_exp,tilt];norm_num
    nlinarith [log_natCast_nonneg m]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)^6)
  refine (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans ?_
  rw [piece,abs_mul,abs_exp,mul_comm (exp _),mul_assoc,← exp_add,
    show -T * cost v.val+tilt m*cost v.val = (tilt m-T)*cost v.val by ring]
  refine (tilt_det w.toScale hh v.val q).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (save_one w v) (budget_nn v.val)) (by positivity : 0 ≤ (14:ℝ)^q)).trans_eq ?_
  field_simp
end
end HeatKernel.FirstFoot.Layer
