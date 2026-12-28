/-
Exact geometric series for a finite degree.
-/
import ClassicalGroups.BoxThreshold

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

def exponent (n : ℕ) (b u : ℝ) (i : ℕ) :=
  b/n * (i*((n:ℝ)-i)*(n+1)/n) - u * (min i (n-i):ℕ)

def q (n : ℕ) (b u : ℝ) (i : ℕ) :=
  if i = 0 then 0 else (n.choose i:ℝ)^2 * exp (-exponent n b u i)

theorem q_nn (n : ℕ) (b u : ℝ) (i : ℕ) : 0 ≤ q n b u i := by
  unfold q;split <;> positivity

theorem dim_col (k : Fin n) : D (col k) = (n.choose k.val : ℝ) := by
  rw [col_choose,hgt,min_def]
  split
  · rfl
  rw [Nat.choose_symm k.isLt.le]

def parts (b u : ℝ) (g : Counts n) := ∏ k : Fin n, q n b u k.val ^ g k

theorem parts_nonneg (b u : ℝ) (g : Counts n) : 0 ≤ parts b u g :=
  prod_nonneg fun _ _ => pow_nonneg (q_nn _ _ _ _) _

theorem pay (h : 0 < n) (b u : ℝ) (m : Reg n) :
    D (draw (canon m))^2 * exp (u*boxes (canon m) - b/n*amount (canon m)) ≤
      parts b u (canon m) := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nonneg_D _) (paid h _).2 2)
    (exp_pos _).le).trans_eq ?_
  rw [amount,boxes,Nat.cast_sum,mul_sum,mul_sum,← sum_sub_distrib,exp_sum,
    ← prod_pow,← prod_mul_distrib,parts]
  refine prod_congr rfl fun k _ => ?_
  by_cases hk : k.val = 0
  · simp [canon_zero m k hk]
  rw [q,if_neg hk,dim_col,exact_col,mul_pow,← exp_nat_mul,← pow_mul,mul_comm _ (2:ℕ),pow_mul,
    exponent,hgt]
  push_cast;ring_nf

def volume (n : ℕ) (b u : ℝ) := ∏ i ∈ range n, (1-q n b u i)
def ticket (b u : ℝ) (v : Row n) := (1/(n.factorial:ℝ))*parts b u v.2

theorem ticket_nn (b u : ℝ) (v : Row n) : 0 ≤ ticket b u v :=
  mul_nonneg (by positivity) (parts_nonneg _ _ _)

theorem ticket_sum (h : ∀ i < n, q n b u i < 1) :
    HasSum (ticket (n:=n) b u) (volume n b u)⁻¹ := by
  have hm := series_all (n:=n) (fun k => q n b u k.val) fun k => ⟨q_nn _ _ _ _,h _ k.isLt⟩
  have hl : HasSum (fun _ : Equiv.Perm (Fin n) => 1/(n.factorial:ℝ)) 1 := by
    convert hasSum_fintype (fun _ : Equiv.Perm (Fin n) => 1/(n.factorial:ℝ)) using 1
    rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hh := cross_nonnegative hl hm (fun _ => by dsimp;positivity) (parts_nonneg b u)
  rw [one_mul,prod_inv_distrib] at hh
  rw [volume,← Fin.prod_univ_eq_prod_range]
  exact hh
end
end HeatKernel.FirstFoot.LateTime.Finite
