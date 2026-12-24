/-
Comparison to the affine solution at arbitrary integer labels.
-/
import FirstFoot.CoolLine

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n : ℕ} {T : ℝ} {X Y : ℤ → ℝ}

theorem period (h : OrderedLift n T X) (k : OrderedLift n T Y) (i : ℤ) :
    diff X Y i = diff X Y (i%n) := by
  have he : i%n+(i/n)*n=i := by rw [Int.emod_def]; ring
  have hx := h.shift_int (i%n) (i/n)
  have hy := k.shift_int (i%n) (i/n)
  rw [he] at hx hy
  rw [diff,hx,hy,diff]
  ring

theorem length (h : OrderedLift n T X) {i j : ℕ} (hi : i ∈ range n) :
    X i-X j ≤ 2*T := by
  rw [mem_range] at hi
  have he := h.strict.monotone (show (i:ℤ) ≤ (j:ℤ)+n by omega)
  rw [h.shift] at he
  linarith only [he]

theorem upper (h : OrderedLift n T X) (k : OrderedLift n T Y)
    {a : ℕ × ℕ} (ha : a ∈ pairs n) : span X Y a ≤ 4*T := by
  obtain ⟨i,j⟩ := a
  obtain ⟨hi,hj⟩ := mem_product.mp ha
  simp only [span,diff]
  linarith only [length h (j := j) hi,length k (j := i) hj]

def scale (n : ℕ) := 4/model n 1

theorem scale_pos (n : ℕ) : 0 < scale n := div_pos (by norm_num) (model_pos _ one_pos)

theorem uniform_bound (A B : Trajectory n) (ht : 0 < T) (hl : T ≤ 1) (i j : ℤ) :
    diff (A.X T) (B.X T) i - diff (A.X T) (B.X T) j ≤ scale n * T^5 := by
  have hn := (A.row T ht).degree_pos ht
  have hh (a : ℕ × ℕ) (ha : a ∈ pairs n) : span (A.X 1) (B.X 1) a ≤ scale n*model n 1 := by
    rw [scale,div_mul_cancel₀ _ (model_pos n one_pos).ne']
    simpa using upper (A.row 1 one_pos) (B.row 1 one_pos) ha
  let a := ((i%n).toNat,(j%n).toNat)
  have ha : a ∈ pairs n := by
    have hi := mem_Ico.mp (mod_mem (k := i) hn)
    have hj := mem_Ico.mp (mod_mem (k := j) hn)
    simp only [a,pairs,mem_product,mem_range]
    omega
  have h := compare A B one_pos (scale_pos n).le hh a ha ht.le hl
  have hm (k : ℤ) : (((k%n).toNat:ℕ):ℤ) = k%n :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  simp only [span,a,hm] at h
  rw [period (A.row T ht) (B.row T ht) i,period (A.row T ht) (B.row T ht) j]
  exact h.trans (mul_le_mul_of_nonneg_left (model_small hn ht) (scale_pos n).le)

theorem gap (A : Trajectory n) (ht : 0 < T) (hl : T ≤ 1) (i : ℤ) :
    2*T/n - scale n*T^5 ≤ A.X T (i+1)-A.X T i := by
  have hn := (A.row T ht).degree_pos ht
  have h := uniform_bound A (uniform hn 0) ht hl i (i+1)
  simp only [diff,uniform,line,slope,Int.cast_add,Int.cast_one,div_eq_mul_inv] at h ⊢
  linarith only [h]

end Cooling

end
end HeatKernel.FirstFoot
