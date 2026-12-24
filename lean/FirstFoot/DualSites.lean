/-
An explicit list of confluent endpoints and the triangular spatial matrix.
-/
import FirstFoot.DualTriangle

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n : ℕ}

structure Sites (n : ℕ) where
  y : Fin n → ℝ
  r : Fin n → ℕ

def sites (m : ℕ) (y : ℝ) : (r : ℕ) → Sites (m+r)
  | 0 => ⟨fun _ => 0,consecutive m⟩
  | r+1 => ⟨Fin.cons y (sites m y r).y, Fin.cons r (sites m y r).r⟩

def Fits (f : Heat n) (a : Sites n) :=
  ∀ t x k j, f.p t x k j = column n (a.y j) t x (a.r j) k

theorem bank_column (m σ : ℕ) (y : ℝ) (r : ℕ) :
    ∀ t x k j, (bank m σ y r).p t x k j =
      column σ ((sites m y r).y j) t x ((sites m y r).r j) k := by
  induction r with
  | zero => exact fun _ _ _ _ => rfl
  | succ r ih =>
    intro t x k j
    cases j using Fin.cases <;>
      simp only [bank,sites,prepend,Fin.cons_zero,Fin.cons_succ,ih]

def tri (n : ℕ) (t v : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => change t v (consecutive n i) (consecutive n j)

def scale (n : ℕ) (t v : ℝ) := ∏ i : Fin n, (2*t)^(consecutive n i) * weight t v

theorem scale_pos (n : ℕ) {t : ℝ} (ht : 0 < t) (v : ℝ) : 0 < scale n t v :=
  prod_pos fun i _ => mul_pos (pow_pos (by positivity) _) (weight_pos ht v)

theorem tri_det (n : ℕ) (t v : ℝ) : (tri n t v).det = (scale n t v:ℂ) := by
  have h : (tri n t v).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    rw [tri,Matrix.of_apply,change,Nat.choose_eq_zero_of_lt (by unfold consecutive; omega)]
    simp
  rw [Matrix.det_of_upperTriangular h]
  simp [tri,change,scale,Complex.ofReal_prod]

theorem reverse_sum_c (f : ℕ → ℂ) (n : ℕ) :
    ∑ j, f (consecutive n j) = ∑ k ∈ range n, f k := by
  rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp (Fin.revPerm (n := n)) (fun j => f j.val)]
  exact sum_congr rfl fun i _ => by simp [Fin.revPerm,consecutive]; congr 1; omega

end DualHeat

end
end HeatKernel.FirstFoot
