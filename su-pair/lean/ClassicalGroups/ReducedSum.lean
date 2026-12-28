/-
Sum the product bound on the remaining columns.
-/
import ClassicalGroups.RemoveLight

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

structure Reduced (n : ℕ) (b u c : ℝ) (i j : Fin n) : Prop where
  rank : 5 ≤ n
  low : 1 ≤ b
  tilt : 1 ≤ u
  small : ∀ k < n, q n b u k < 1
  distinct : i ≠ j
  left : hgt i = 1
  right : hgt j = 1
  reserve : (mark n:ℝ) < (c*n^2*exp (-b)*exp (u*mark n) +
    (mark n:ℝ)*(1+q n b u i.val+q n b u j.val))*volume n b u

def charge (b u : ℝ) (i j : Fin n) (v : Row n) :=
  (1/(n.factorial:ℝ))*(parts b u v.2 - credit b u i j v.2)

variable {c : ℝ} {i j : Fin n}

theorem charge_nn (b u : ℝ) (h : i ≠ j) (v : Row n) : 0 ≤ charge b u i j v :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (credit_le b u h _))

theorem charge_sum (h : Reduced n b u c i j) :
    HasSum (charge b u i j) ((volume n b u)⁻¹-(1+q n b u i.val+q n b u j.val)) := by
  have hm : HasSum (parts (n:=n) b u) (volume n b u)⁻¹ := by
    rw [volume,← Fin.prod_univ_eq_prod_range,← prod_inv_distrib]
    exact series_all _ fun k => ⟨q_nn _ _ _ _,h.small _ k.isLt⟩
  have hl : HasSum (fun _ : Equiv.Perm (Fin n) => 1/(n.factorial:ℝ)) 1 := by
    convert hasSum_fintype (fun _ : Equiv.Perm (Fin n) =>
      1/(n.factorial:ℝ)) using 1
    rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hh := cross_nonnegative hl (hm.sub (credit_sum b u i j))
    (fun _ => by dsimp;positivity) (fun _ => sub_nonneg.mpr (credit_le b u h.distinct _))
  rw [one_mul] at hh
  exact hh

def due (b u t : ℝ) (i j : Fin n) (m : Reg n) := fee n b u t * charge b u i j (encode m)

theorem due_nn (b u t : ℝ) (h : i ≠ j) (m : Reg n) : 0 ≤ due b u t i j m :=
  mul_nonneg (fee_nn _ _ _ _) (charge_nn _ _ h _)

theorem due_sum (h : Reduced n b u c i j) (t : ℝ) : Summable (due b u t i j) :=
  ((charge_sum h).summable.comp_injective encode_inj).mul_left _

theorem excess (h : Reduced n b u c i j) (t : ℝ) :
    ∑' m, due b u t i j m < c*n^3*exp (-(n*t)) := by
  have hn : 0 < n := by linarith [h.rank]
  have hv : 0 < volume n b u := prod_pos fun k hk => sub_pos.mpr (h.small k (mem_range.mp hk))
  refine lt_of_le_of_lt (b := fee n b u t*((volume n b u)⁻¹-(1+q n b u i.val+q n b u j.val))) ?_ ?_
  · rw [← ((charge_sum h).mul_left (fee n b u t)).tsum_eq]
    exact Summable.tsum_le_tsum_of_inj encode encode_inj
      (fun _ _ => mul_nonneg (fee_nn _ _ _ _) (charge_nn _ _ h.distinct _)) (fun _ => le_rfl)
      (due_sum h t) ((charge_sum h).summable.mul_left _)
  rw [mul_sub,sub_lt_iff_lt_add,← div_eq_mul_inv,div_lt_iff₀ hv,fee,mul_right_comm (n:ℝ)]
  apply (mul_lt_mul_of_pos_left h.reserve (by positivity : 0 < n*exp (b-n*t-u*mark n))).trans_eq
  rw [exp_sub,exp_sub,exp_neg,exp_neg]
  field_simp
end
end HeatKernel.FirstFoot.LateTime.Finite
