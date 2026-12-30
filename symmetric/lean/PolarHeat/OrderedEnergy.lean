/-
The decreasing absolute-coordinate version of equation (classC).
-/
import PolarHeat.SignedEnergy
import Mathlib.Data.Fin.Tuple.Sort

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

lemma price_perm (a : Fin (n+1) → ℝ) (p : Equiv.Perm (Fin (n+1))) :
    price m s (a ∘ p) = price m s a := by
  let F := fun i j => if i = j then (0:ℝ) else max (a i) (a j)
  have he (i j) : (if i = j then (0:ℝ) else max ((a ∘ p) i) ((a ∘ p) j)) = F (p i) (p j) := by
    simp [F]
  simp only [price,he]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp p (fun i => a i ^ 2),Equiv.sum_comp p a]
  simp_rw [Equiv.sum_comp p (F _)]
  rw [Equiv.sum_comp p (fun i => ∑ j,F i j)]

lemma price_sorted {a : Fin (n+1) → ℝ} (ha : Antitone a) :
    price m (s+2*l) a =
      ∑ i, (a i ^ 2 + (((n-i.val:ℕ):ℝ)*m+s/2+l)*a i) := by
  let F := fun i j => if i < j then a i else 0
  have h (i j) : (if i = j then (0:ℝ) else max (a i) (a j)) = F i j + F j i := by
    rcases lt_trichotomy i j with he|rfl|he
    · simp [F,he.ne,he,he.not_gt,max_eq_left (ha he.le)]
    · simp [F]
    simp [F,he.ne',he,he.not_gt,max_eq_right (ha he.le)]
  have h₁ (i) : ∑ j,F i j = ((n-i.val:ℕ):ℝ)*a i := by
    simp [F,← sum_filter,filter_lt_eq_Ioi,Fin.card_Ioi]
  unfold price
  simp_rw [h,sum_add_distrib]
  rw [sum_comm (f := fun i j => F j i)]
  simp_rw [h₁]
  rw [← two_mul,← mul_assoc,div_mul_cancel₀ _ two_ne_zero,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem Dispersion.ordered (h : Dispersion r s l m f R) (x : V) :
    ∃ p : Equiv.Perm (Fin (n+1)), let a := magnitude f x ∘ p
      Antitone a ∧ r*energy R x =
        ∑ i, (a i ^ 2 + (((n-i.val:ℕ):ℝ)*m+s/2+l)*a i) := by
  let u := fun i => -(magnitude f x i)
  let p := Tuple.sort u
  have ha : Antitone (magnitude f x ∘ p) :=
    fun i j he => neg_le_neg_iff.mp (Tuple.monotone_sort u he)
  exact ⟨p,ha,(h.formula x).trans ((price_perm _ p).symm.trans (price_sorted ha))⟩

end
end PolarHeat.ClassicalType
