/-
The total order is fixed by a residue modulo twice the degree.
-/
import FirstFoot.ArcFold

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ArcRank

variable {n : ℕ} {X : ℤ → ℝ} {T : ℝ} {i j a l : ℤ}

theorem shift (hr : OrderedLift n T X) (l i k : ℤ) :
    block X l (i+k*n) = block X l i := by
  unfold block
  rw [add_right_comm,hr.shift_int,hr.shift_int]
  ring

variable {edge : ℕ} (m : Motion n edge)

theorem fixed_rank (ht : 0 < T) (hij : i < j) (hji : j < i+n) (hl : 0 < l) (hu : l < n) :
    let r := (i+j+l+1)%(2*n)
    (block (m.X T) l j < block (m.X T) l i ↔ r < n) ∧
    (block (m.X T) l i < block (m.X T) l j ↔ (n:ℤ) ≤ r) := by
  intro r
  let k := -((i+j+l+1)/(2*n))
  have h₀ : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have h₁ : r < 2*n := Int.emod_lt_of_pos _ (by omega)
  have he : i+k*n+(j+k*n)+l = r-1 := by
    unfold r k
    rw [Int.emod_def]
    ring
  have hr := (m.row T ht).toOrderedLift
  rcases lt_or_ge r (n:ℤ) with hr'|hr'
  · have hh := compare hr (m.strict_fold ht (a := r-1) (by omega) (by omega))
      he (by omega) (by omega) hl hu
    rw [shift hr,shift hr] at hh
    exact ⟨iff_of_true hh hr',iff_of_false hh.not_gt hr'.not_ge⟩
  have hs : j+(k-1)*n+(i+k*n)+l = r-1-n := by linarith only [he]
  have hh := compare hr (m.strict_fold ht (a := r-1-n) (by omega) (by omega))
    hs (by rw [sub_mul,one_mul]; omega) (by rw [sub_mul,one_mul]; omega) hl hu
  rw [shift hr,shift hr] at hh
  exact ⟨iff_of_false hh.not_gt hr'.not_gt,iff_of_true hh hr'⟩

end ArcRank

end
end HeatKernel.FirstFoot
