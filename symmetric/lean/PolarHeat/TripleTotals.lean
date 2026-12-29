/-
Closed form for the total contribution of all pairs at the thirds.
-/
import PolarHeat.TripleCorrection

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


lemma weight_sums (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) :
    (∑ i,weight j k i) = 3 ∧ ∑ i, weight j k i * weight j k i = 3 := by
  have ht : (∑ i,weight j k i) = 3 := by
    simp only [weight,← sum_filter]
    rw [show univ.filter (fun i => i ∈ ({0,j,k} : Finset _)) = {0,j,k} by ext; simp]
    simp [Ne.symm hj,Ne.symm hk,he]
  have hx (i) : weight j k i * weight j k i = weight j k i := by unfold weight;split <;> simp
  exact ⟨ht,by simp_rw [hx];exact ht⟩

lemma Chart.single (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) :
    ∑ i, singleSlope r f j k i = tripod := by
  have ht (i) : singleSlope r f j k i =
      (if i = 0 then -fSlope (2/3) else 0) + (if i = j then fSlope (1/3) else 0) +
      (if i = k then fSlope (1/3) else 0) := by
    simp only [singleSlope,slopeTest,point,direction,inner_add_right,inner_neg_right,
      real_inner_smul_right,h.dual]
    by_cases hi : i = 0
    · subst i;norm_num [Ne.symm hj,Ne.symm hk]
    by_cases hij : i = j
    · subst i;norm_num [hj,he]
    by_cases hik : i = k
    · subst i;norm_num [hk,Ne.symm he]
    simp [hi,hij,hik]
  simp [ht,sum_add_distrib,tripod]
  ring

lemma offDiag {I : Type} [Fintype I] [DecidableEq I] (g : I → I → ℝ) :
    (∑ i, ∑ j, if i = j then 0 else g i j) =
      (∑ i, ∑ j, g i j) - ∑ i,g i i := by
  have he (i j) : (if i = j then 0 else g i j) =
      g i j - (if i = j then g i j else 0) := by split <;> simp
  simp [he,sum_sub_distrib]

lemma sum_pairs (a b : Fin (n+1) → ℝ) (ha : ∑ i,a i = tripod)
    (hb : ∑ i,b i = 3) (hd : ∑ i,b i*b i = 3) :
    (∑ i, ∑ l, if i = l then 0 else 2*(a i + a l - tripod*b i*b l)) =
      4*((n:ℝ)-3)*tripod := by
  rw [offDiag (fun i l => 2*(a i + a l - tripod*b i*b l))]
  simp_rw [mul_assoc tripod,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one,← mul_sum,← sum_mul,ha,hb,hd]
  ring
end
end PolarHeat.ClassicalType
