/-
The one-variable Jacobi parameters for the even and odd orthogonal
and compact symplectic groups. The coordinate is (1 + cos θ)/2.
The polynomial diffusion sends qₖ to λₖ(qₖ₋₁ − qₖ), with qₖ = scale k × x^k.
The factors cutoff m j express qₘ in the eigenbasis.
-/
import Mathlib

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

inductive Family
  | evenSO | oddSO | compactSp
  deriving DecidableEq, Fintype

namespace Family

def shift : Family → ℕ
  | evenSO => 0
  | oddSO => 1
  | compactSp => 2

def alpha : Family → ℝ
  | evenSO | oddSO => 1/2
  | compactSp => 3/2

variable (G : Family)

def rate (k : ℕ) : ℝ := k * ((k:ℝ) + G.shift)

def scale (k : ℕ) : ℝ :=
  ∏ i ∈ range k, ((i:ℝ) + G.shift + 1) / (i + G.alpha)

def cutoff (m j : ℕ) : ℝ :=
  ∏ i ∈ range j, ((m:ℝ) - i) / ((m:ℝ) + G.shift + 1 + i)

variable {m j k : ℕ}

theorem alpha_pos : 0 < G.alpha := by cases G <;> norm_num [alpha]

theorem rate_mono : StrictMono G.rate := by
  intro i j hij
  have h : (i:ℝ) < j := by exact_mod_cast hij
  have : 0 < (j:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt hij
  unfold rate
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h.le (by linarith) (by positivity) this

@[simp] theorem rate_zero : G.rate 0 = 0 := by simp [rate]
theorem rate_pos (h : 0 < k) : 0 < G.rate k := by simpa using G.rate_mono h
theorem rate_nn (k : ℕ) : 0 ≤ G.rate k := by unfold rate; positivity

theorem rate_diff (i j : ℕ) : G.rate j - G.rate i = (j - (i:ℝ)) * (j + i + (G.shift:ℝ)) := by
  unfold rate; ring

theorem scale_pos (k : ℕ) : 0 < G.scale k := by
  have := G.alpha_pos
  exact prod_pos fun i _ => by positivity

theorem scale_bound (k : ℕ) : G.scale k ≤ 6^k := by
  calc
    _ ≤ ∏ _ ∈ range k, (6:ℝ) := by
      apply Finset.prod_le_prod
      · intro i _; have := G.alpha_pos; positivity
      intro i _
      apply (div_le_iff₀ (add_pos_of_nonneg_of_pos (by positivity) G.alpha_pos)).mpr
      cases G <;> simp only [shift,alpha] <;> push_cast <;> linarith [(show (0:ℝ) ≤ i by positivity)]
    _ = _ := by simp

@[simp] theorem cutoff_zero (m : ℕ) : G.cutoff m 0 = 1 := by simp [cutoff]

theorem cutoff_step (m j : ℕ) :
    G.cutoff m (j+1) = G.cutoff m j * ((m - (j:ℝ)) / ((m:ℝ) + G.shift + 1 + j)) :=
  prod_range_succ _ _

theorem cutoff_pos (h : j ≤ m) : 0 < G.cutoff m j := by
  apply prod_pos
  intro i hi
  have h' : (i:ℝ) < m := by exact_mod_cast (mem_range.mp hi).trans_le h
  exact div_pos (sub_pos.mpr h') (by positivity)

theorem cutoff_vanish (h : m < j) : G.cutoff m j = 0 :=
  Finset.prod_eq_zero (mem_range.mpr h) (by simp)

theorem cutoff_nn (m j : ℕ) : 0 ≤ G.cutoff m j := by
  rcases le_or_gt j m with h|h
  · exact (G.cutoff_pos h).le
  exact (G.cutoff_vanish h).ge

theorem cutoff_le (m j : ℕ) : G.cutoff m j ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [cutoff_step]
    refine (mul_le_of_le_one_right (G.cutoff_nn m j) ?_).trans ih
    rw [div_le_iff₀ (by positivity)]
    linarith [(show (0:ℝ) ≤ j by positivity), (show (0:ℝ) ≤ G.shift by positivity)]

/-- Multiplication by the spectral parameter is a difference in the cutoff. -/
theorem cutoff_rate (m j : ℕ) : G.rate (m+1) * G.cutoff m j =
    (G.rate (m+1) - G.rate j) * G.cutoff (m+1) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [cutoff_step,cutoff_step,← mul_assoc,ih,rate_diff,rate_diff]
    push_cast
    have h : (0:ℝ) < m + G.shift + 1 + j := by positivity
    field_simp
    ring

theorem choose_factor (a j : ℕ) :
    ∏ i ∈ range j, ((a:ℝ) + 1 + i) / (i + 1) = (Nat.choose (a+j) j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ,ih,← mul_div_assoc,div_eq_iff (by positivity)]
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq (a+j) j)
    rw [← Nat.add_assoc a]
    push_cast at h
    rw [← h]
    ring

theorem cutoff_diag (j : ℕ) :
    (G.cutoff j j)⁻¹ = (Nat.choose (j+G.shift+j) j : ℝ) := by
  rw [← choose_factor]
  unfold cutoff
  rw [prod_div_distrib,prod_div_distrib,inv_div]
  push_cast
  congr 1
  rw [← prod_range_reflect (fun i => (i:ℝ)+1) j]
  exact prod_congr rfl fun i h => by
    have hi := mem_range.mp h
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    ring

theorem cutoff_diag_bound (j : ℕ) :
    (G.cutoff j j)⁻¹ ≤ 2^(j+G.shift+j) := by
  rw [cutoff_diag]
  exact_mod_cast Nat.choose_le_two_pow (j+G.shift+j) j

theorem cutoff_limit (j : ℕ) : Tendsto (fun m => G.cutoff m j) atTop (𝓝 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht : Tendsto (fun m : ℕ => (m:ℝ) + G.shift + 1 + j) atTop atTop :=
      tendsto_atTop_mono (fun m => by grind [Nat.cast_nonneg]) tendsto_natCast_atTop_atTop
    have ha := (tendsto_const_nhds (x := (G.shift:ℝ)+1+2*j)).div_atTop ht
    have hh := ih.mul (tendsto_const_nhds (x := (1:ℝ)) |>.sub ha)
    rw [sub_zero,mul_one] at hh
    refine hh.congr fun m => ?_
    rw [cutoff_step]
    congr 1
    field_simp
    ring
end Family
end
end HeatKernel.ClassicalGroups
