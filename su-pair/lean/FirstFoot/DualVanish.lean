/-
Finite character moments and their ordinary Vandermonde boundary case.
-/
import FirstFoot.DualEarly

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n d : ℕ} {y : ℝ} {x : ℕ → ℂ}

def momentAt (n d : ℕ) (x : ℕ → ℂ) (y : ℝ) (k : ℕ) :=
  ∑ i ∈ range d, character n k y 0 i * x i

def Vanish (n d : ℕ) (x : ℕ → ℂ) (y : ℝ) (r : ℕ) :=
  ∀ k, k < r → momentAt n d x y k = 0

theorem single_site (h : Vanish n d x y d) : ∀ i, i < d → x i = 0 := by
  let b : Fin d → ℂ := fun i => xi n i.val
  let w : Fin d → ℂ := fun i => Complex.exp (b i*y) * x i
  have hb : Function.Injective b :=
    fun _ _ e => Fin.ext (Int.ofNat_injective (xi_injective n e))
  have hd : (Matrix.vandermonde b).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose,Matrix.det_vandermonde_ne_zero_iff]
    exact hb
  have he : (Matrix.vandermonde b).transpose.mulVec w = 0 := by
    funext j
    have hh := h j.val j.isLt
    rw [momentAt,← Fin.sum_univ_eq_sum_range] at hh
    refine Eq.trans ?_ hh
    rw [Matrix.mulVec_apply,dotProduct]
    apply sum_congr rfl
    intro i _
    change (Matrix.vandermonde b).transpose j i * w i = _
    rw [Matrix.transpose_apply,Matrix.vandermonde_apply,character,sub_zero]
    unfold w b
    ring
  intro i hi
  have hz := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hd he) ⟨i,hi⟩
  exact (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)

def partialSum (x : ℕ → ℂ) (i : ℕ) := ∑ j ∈ range (i+1), x j

theorem abel (u x : ℕ → ℂ) (d : ℕ) :
    ∑ i ∈ range (d+1), u i*x i = u d * partialSum x d +
      ∑ i ∈ range d, (u i - u (i+1))*partialSum x i := by
  induction d with
  | zero => simp [partialSum]
  | succ d ih =>
    have he : partialSum x (d+1) = partialSum x d + x (d+1) := sum_range_succ x _
    rw [sum_range_succ,ih,he,sum_range_succ _ d]
    ring

end DualHeat

end
end HeatKernel.FirstFoot
