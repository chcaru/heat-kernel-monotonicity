/-
Reversal on marked integer tuples, including zero-weight collisions and the three conditional moments.
-/
import ClassicalGroups.TangentPayment

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section



variable {n : ℕ} {z t s : ℝ}


open Weyl Moves
open Transitions (size)

def price (m : Config n) (i : Fin n) := 2*(coord (m i)+y n 0)+1
def reverseAt (m : Config n) (i : Fin n) : Config n :=
  fun j => -step m i j + (n:ℤ)-1

theorem step_back (m : Config n) (i : Fin n) :
    step (reverseAt m i) i = fun j => -m j + ((n:ℤ)-1) := by
  funext j;unfold reverseAt step;ring

theorem reverse_inv (i : Fin n) : Function.Involutive (fun m : Config n => reverseAt m i) := by
  intro m
  funext j
  change -step (reverseAt m i) i j + (n:ℤ)-1 = _
  rw [step_back];ring

theorem reverse_price (m : Config n) (i : Fin n) :
    price (reverseAt m i) i = -price m i := by
  simp [price,reverseAt,step,coord,y];ring

theorem reverse_Q (m : Config n) (i : Fin n) :
    Q 0 (reverseAt m i) = Q 0 m + price m i := by
  have he (j : Fin n) : (coord (reverseAt m i j) + y n 0)^2 =
      (coord (m j)+y n 0)^2 + if j = i then price m i else 0 := by
    by_cases h : j = i
    · subst j;simp [price,reverseAt,step,coord,y];ring
    simp [reverseAt,step,coord,y,h];ring
  simp [Q,he,sum_add_distrib]

def marked (t : ℝ) (m : Config n) (i : Fin n) :=
  size m * size (step m i) * factorials n^2/n.factorial * exp (-t*Q 0 m) / H n t 0

theorem marked_pos (ht : 0 < t) (m : Config n) (i : Fin n) : 0 ≤ marked t m i := by
  have := H_pos n ht 0
  have := nonneg_step m i
  unfold marked
  positivity

theorem marked_balance (t : ℝ) (m : Config n) (i : Fin n) :
    marked t (reverseAt m i) i = marked t m i * exp (-t*price m i) := by
  have h : size (reverseAt m i)*size (step (reverseAt m i) i) = size m*size (step m i) := by
    rw [step_back,show reverseAt m i = fun j => (-step m i) j + ((n:ℤ)-1)
      by funext j;rw [reverseAt,Pi.neg_apply];ring]
    change size _*size (fun j => (-m) j+((n:ℤ)-1)) = _
    rw [size_shift,size_shift,reflect_product,mul_comm]
  rw [marked,marked,h,reverse_Q,mul_add,exp_add]
  ring


def coords (m : Config n) (i : Fin n) := coord (m i)+y n 0
def select (m : Config n) (i : Fin n) := Moves.A (coords m) univ i

theorem marked_eq (t : ℝ) (m : Config n) (i : Fin n) :
    marked t m i = law t 0 m * select m i := by
  rw [marked,law,mass,volume_eq]
  by_cases h : size m = 0
  · simp [h]
  have he : Moves.A (Moves.scalar m) univ i = select m i := by
    simp [select,Moves.A,coords,coord,Moves.scalar]
  rw [step_ratio ((Transitions.nonsingular _).mp h),he]
  ring

set_option maxHeartbeats 400000 in
theorem selection {m : Config n} (hm : size m ≠ 0) :
    ∑ j, select m j = (n:ℝ) ∧
    ∑ j, select m j*price m j = (n:ℝ)^2 + 2*S 0 m ∧
    ∑ j, select m j*price m j^2 =
      (n:ℝ)^3+4*n*S 0 m+4*(Q 0 m-rhoSq n) := by
  have hc : Function.Injective (coords m) := by
    intro a b h
    exact (Transitions.nonsingular _).mp hm (Int.cast_injective (α:=ℝ) (add_right_cancel h))
  obtain ⟨h0,h1,h2⟩ := three_moments univ hc
  simp only [card_univ,Fintype.card_fin] at h0 h1 h2
  change ∑ j, select m j = (n:ℝ) at h0
  change ∑ j, select m j*coords m j = S 0 m + _ at h1
  change ∑ j, select m j*coords m j^2 = Q 0 m + _*S 0 m + _ at h2
  have hp (j : Fin n) : price m j = 2*coords m j+1 := rfl
  have hs (j : Fin n) : price m j^2 = 4*coords m j^2 + 4*coords m j + 1 := by rw [hp];ring
  refine ⟨h0,?_,?_⟩
  · simp only [hp,mul_add,mul_one,mul_left_comm _ (2:ℝ),sum_add_distrib,← mul_sum,h0,h1]
    ring
  simp only [hs,mul_add,mul_one,mul_left_comm _ (4:ℝ),sum_add_distrib,← mul_sum,h0,h1,h2,rhoSq]
  ring
end
end HeatKernel.FirstFoot.Ensemble
