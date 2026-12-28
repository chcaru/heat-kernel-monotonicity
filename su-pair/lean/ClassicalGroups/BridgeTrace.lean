/-
Taking the trace of the heat identity. The lower powers give repeated rows.
-/
import ClassicalGroups.MovingImage

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}

variable {v : Fin n → ℤ} {i : Fin n}

def table (a c t : ℝ) (v : Fin n → ℤ) (x : Vec n) : Table n :=
  fun i j => f a c t (v i) (consecutive n j) (x i)
def td (a c t : ℝ) (v : Fin n → ℤ) (x : Vec n) : Table n :=
  fun i j => ft a c t (v i) (consecutive n j) (x i)
def row (t : ℝ) (h : ℕ → ℝ) (k : ℕ) :=
  -((4*k+2)/t) * h k + k*((k:ℝ)-1)*h (k-2)
def residual (a c t : ℝ) (v : Fin n → ℤ) (x : Vec n) : Table n :=
  fun i j => row t (fun k => f a c t (v i) k (x i)) (consecutive n j)

theorem repeated (a c t : ℝ) (v : Fin n → ℤ) (x : Vec n) (i : Fin n) :
    det (Function.update (swap (table a c t v x)) i (swap (residual a c t v x) i)) =
      -((4*(consecutive n i:ℝ)+2)/t)*det (table a c t v x) := by
  let A := swap (table a c t v x)
  let y := fun j => f a c t (v j) (consecutive n i-2) (x j)
  let k := consecutive n i
  have he : swap (residual a c t v x) i =
      (-((4*k+2)/t)) • A i + ((k:ℝ)*(k-1:ℝ)) • y := by
    ext; rfl
  rw [he,update_linear,Function.update_eq_self,show det A = _ from swap_det _,add_eq_left]
  by_cases hk : k < 2
  · have hh : (k:ℝ)*(k-1:ℝ) = 0 := by interval_cases k <;> norm_num
    rw [hh,zero_mul]
  have hl : k < n := ShortTime.index_lt i
  let j := (⟨k-2,by omega⟩ : Fin n).rev
  have hj : consecutive n j = k-2 := by simp [j,ShortTime.index_rev]
  have hji : j ≠ i := by intro h;rw [h] at hj;change k = k-2 at hj;omega
  have hey : y = A j := by
    funext l
    change _ = f a c t (v l) (consecutive n j) (x l)
    rw [hj]
  rw [hey,repeated_row _ i j hji,mul_zero]


theorem trace (a c t : ℝ) (v : Fin n → ℤ) (x : Vec n) :
    change (table a c t v x) (residual a c t v x) =
      -(2*(n:ℝ)^2/t)*det (table a c t v x) := by
  rw [change_swap,change]
  simp only [repeated,← sum_mul,sum_neg_distrib,← sum_div,sum_add_distrib,← mul_sum,
    ← Nat.cast_sum,Weyl.degree_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Transitions.degree_real];ring

def full (a c t : ℝ) (v : Fin n → ℤ) (x : Vec n) :=
  (4:ℝ) • td a c t v x + residual a c t v x

theorem combined (a c t : ℝ) (v : Fin n → ℤ) (x : Vec n) :
    change (table a c t v x) (full a c t v x) =
      4 * change (table a c t v x) (td a c t v x) -
      (2*(n:ℝ)^2/t)*det (table a c t v x) := by
  rw [sub_eq_add_neg,← neg_mul,← trace]
  unfold change
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simpa only [full,Pi.add_apply,Pi.smul_apply,one_smul,one_mul] using (update_linear (table a c t v x) i
    (td a c t v x i) (residual a c t v x i) 4 1)
end
end HeatKernel.FirstFoot.Bridge
