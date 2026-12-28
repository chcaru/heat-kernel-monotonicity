/-
A polynomial form of the interaction drift. Divided differences avoid
division by angle gaps, even when several coordinates coincide.
-/
import ClassicalGroups.Drift
import ClassicalGroups.Trace

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


variable {r : ℕ}

def pS (x : Coord r) (k : ℕ) := ∑ i, x i ^ k

def dividedPower (k : ℕ) (u v : ℝ) := ∑ j ∈ range (k+1), u^j * v^(k-j)

def interaction (k : ℕ) (u v : ℝ) := dividedPower k u v - dividedPower (k+1) u v

def pairDrift (x : Coord r) (k : ℕ) := ∑ i, ∑ j ∈ Ioi i, interaction k (x j) (x i)

theorem interaction_mul (k : ℕ) (u v : ℝ) :
    interaction k u v * (u-v) = (u^(k+1)-u^(k+2)) - (v^(k+1)-v^(k+2)) := by
  unfold interaction dividedPower
  rw [sub_mul]
  have h (l : ℕ) : (∑ i ∈ range (l+1), u^i * v^(l-i)) * (u-v) = u^(l+1)-v^(l+1) := by
    simpa using geom_sum₂_mul u v (l+1)
  rw [h,h]
  ring

theorem interaction_symm (k : ℕ) (u v : ℝ) : interaction k u v = interaction k v u := by
  have h (l) : dividedPower l u v = dividedPower l v u := by
    simpa [dividedPower] using geom_sum₂_comm u v (l+1)
  rw [interaction,h,h (k+1),interaction]

theorem dividedPower_diag (k : ℕ) (u : ℝ) :
    dividedPower k u u = (k+1:ℝ) * u^k := by
  have he (i) (hi : i ∈ range (k+1)) : u^i * u^(k-i) = u^k := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [dividedPower,sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]

theorem convolution_eq (x : Coord r) (k : ℕ) :
    convolution (pS x) k = ∑ i, ∑ j, dividedPower k (x j) (x i) := by
  unfold convolution pS dividedPower
  simp only [mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem triangular_sum (F : Fin r → Fin r → ℝ) (h : ∀ i j, F i j = F j i) :
    ∑ i, ∑ j, F i j = (∑ i, F i i) + 2 * (∑ i, ∑ j ∈ Ioi i, F i j) := by
  let f := fun i j => if i < j then F i j else 0
  have he (i j) : F i j = (if i = j then F i i else 0) + f i j + f j i := by
    unfold f
    rcases lt_trichotomy i j with hl|hl|hl
    · simp [hl,hl.ne,hl.not_gt]
    · simp [hl]
    simp [hl,hl.ne',hl.not_gt,h i j]
  have ht : (∑ i, ∑ j, f i j) = ∑ i, ∑ j ∈ Ioi i, F i j := by
    simp [f,← sum_filter,Finset.filter_lt_eq_Ioi]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [he]
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  rw [sum_comm (f := fun i j => f j i),ht]
  ring

theorem pair_eq (x : Coord r) (k : ℕ) :
    convolution (pS x) k - convolution (pS x) (k+1) =
    ((k+1:ℝ)*pS x k - (k+2:ℝ)*pS x (k+1)) + 2 * pairDrift x k := by
  rw [convolution_eq,convolution_eq]
  simp only [← sum_sub_distrib]
  change (∑ i, ∑ j, interaction k (x j) (x i)) = _
  rw [triangular_sum (fun i j => interaction k (x j) (x i)) (fun _ _ => interaction_symm ..)]
  congr 1
  simp only [pS,interaction,dividedPower_diag,sum_sub_distrib,← mul_sum,Nat.cast_succ]
  ring

def liftS (G : Family) (x : Coord r) (k : ℕ) := pS x k + G.extra/2

def driftAt (G : Family) (x : Coord r) (k : ℕ) :=
  (k+G.alpha) * pS x k - (k + G.shift + 1) * pS x (k+1) + 2 * pairDrift x k

theorem drift_family (G : Family) (x : Coord r) (k : ℕ) :
    drift ((if G = .compactSp then (-1:ℝ) else 1) - (2*r+G.extra))
      (liftS G x) k = driftAt G x k := by
  have he : pS x 0 = ↑r := by simp [pS]
  have hv := drift_shift (if G = .compactSp then (-1:ℝ) else 1) G.extra (pS x) k
  rw [he,add_sub_assoc _ (convolution _ _) (convolution _ _),pair_eq] at hv
  unfold liftS driftAt
  rw [hv]
  cases G <;> simp [Family.shift,Family.alpha,Family.extra] <;> ring
end Polar
end
end HeatKernel.ClassicalGroups
