/-
The real period acts by a triangular matrix of determinant one after scaling.
-/
import FirstFoot.ZeroPascal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n m : ℕ} {T : ℝ}

def triangle (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (consecutive n i).choose (consecutive n j)

theorem triangle_det (n : ℕ) : (triangle n).det = 1 := by
  have h : (triangle n).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    rw [triangle,Matrix.of_apply,Nat.choose_eq_zero_of_lt (by unfold consecutive; omega),Nat.cast_zero]
  rw [Matrix.det_of_upperTriangular h]
  simp [triangle]

theorem reverse_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ j, f (consecutive n j) = ∑ k ∈ range n, f k := by
  rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp (Fin.revPerm (n := n)) (fun j => f j.val)]
  exact sum_congr rfl fun i _ => by simp [Fin.revPerm,consecutive]; congr 1; omega

theorem triangle_mul (M : ℕ → ℝ) (i : Fin n) :
    ∑ j, triangle n i j * M (consecutive n j) = pascal (consecutive n i) M := by
  let f (k : ℕ) := ((consecutive n i).choose k:ℝ)*M k
  change ∑ j, f (consecutive n j) = _
  rw [reverse_sum]
  symm
  apply sum_subset (range_mono (by unfold consecutive; omega))
  intro j _ hj
  rw [mem_range] at hj
  simp [Nat.choose_eq_zero_of_lt (show consecutive n i < j by omega)]

def Columns (f : Heat n) (σ : ℕ) := ∀ j, ∃ y r, ∀ t x k, f.p t x k j = column σ y t x r k

theorem columns (m r σ : ℕ) (y : ℝ) : Columns (bank m σ y r) σ := by
  induction r with
  | zero => exact fun j => ⟨0,consecutive m j,fun _ _ _ => rfl⟩
  | succ r ih =>
    intro j
    cases j using Fin.cases
    · exact ⟨y,r,fun t x k => by rw [bank]; simp [prepend]⟩
    next j =>
      obtain ⟨u,d,h⟩ := ih j
      exact ⟨u,d,fun t x k => by rw [bank]; simp [prepend,h]⟩

theorem columns_period {f : Heat n} {σ : ℕ} (h : Columns f σ) (ht : 0 < T) (x : ℝ) :
    f.eval T (x+2*T) = ((-1)^σ * exp (x+T))^n * f.eval T x := by
  let M (z : ℝ) := Matrix.of (f.p T z ∘ consecutive n)
  have he : M (x+2*T) = ((-1)^σ * exp (x+T)) • (triangle n * M x) := by
    ext i j
    obtain ⟨y,r,hj⟩ := h j
    simp only [M,Matrix.of_apply,Function.comp_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,hj]
    rw [shift_column _ _ _ ht,triangle_mul (column σ y T x r)]
  change (M (x+2*T)).det = _ * (M x).det
  rw [he,Matrix.det_smul,Matrix.det_mul,triangle_det,one_mul,Fintype.card_fin]

end ThetaRows

end
end HeatKernel.FirstFoot
