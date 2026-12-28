/-
Squared column angles are maximal on an eigenbasis. Every maximizing
basis yields the same angle multiset, including all multiplicities.
-/
import ClassicalGroups.AnglesAlong

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {b : OrthonormalBasis ι ℂ E} {P Q : Motion E} {a : ι → ℝ}

theorem Resolves.jensen (h : Resolves b P Q a) (v : OrthonormalBasis κ ℂ E) (i : κ) :
    costs v P Q i ^ 2 ≤ ∑ j, overlap v b i j * costs b P Q j ^ 2 := by
  have e (j : ι) : costs b P Q j = arccos (cos (a j)) := by
    rw [h.cost_eq,← cos_abs,arccos_cos (abs_nonneg _) (h.1 _)]
  simp only [e]
  rw [costs,distanceAngle,h.mixture v]
  exact jensen_angle (p := fun j => cos (a j)) (overlap_nonneg v i)
    (overlap_sum v i) (fun _ => ⟨neg_one_le_cos _,cos_le_one _⟩)

theorem mix_sum (v : OrthonormalBasis κ ℂ E) (b : OrthonormalBasis ι ℂ E) (p : ι → ℝ) :
    (∑ i, ∑ j, overlap v b i j * p j) = ∑ j, p j := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← Finset.sum_mul,sum_overlap,one_mul]

theorem Resolves.maximal (h : Resolves b P Q a) (v : OrthonormalBasis κ ℂ E) :
    price v P Q ≤ price b P Q :=
  (sum_le_sum (s := univ) fun i _ => h.jensen v i).trans_eq (mix_sum v b _)

theorem Resolves.tight (h : Resolves b P Q a) {v : OrthonormalBasis κ ℂ E}
    (hv : price v P Q = price b P Q) (i : κ) (j : ι) (hij : 0 < overlap v b i j) :
    costs v P Q i = costs b P Q j := by
  have he := (sum_eq_sum_iff_of_le (s := univ) (fun i _ => h.jensen v i)).mp
    (hv.trans (mix_sum v b (fun j => costs b P Q j ^ 2)).symm) i (mem_univ _)
  have e (j : ι) : costs b P Q j = arccos (cos (a j)) := by
    rw [h.cost_eq,← cos_abs,arccos_cos (abs_nonneg _) (h.1 _)]
  simp only [e] at he ⊢
  rw [costs,distanceAngle,h.mixture v] at he ⊢
  exact congrArg arccos (jensen_exact (p := fun j => cos (a j))
    (overlap_nonneg v i) (overlap_sum v i) (fun _ => ⟨neg_one_le_cos _,cos_le_one _⟩)
    he j hij).symm

theorem Resolves.histogram (h : Resolves b P Q a) {v : OrthonormalBasis κ ℂ E}
    (hv : price v P Q = price b P Q) (f : ℝ → ℝ) :
    ∑ i, f (costs v P Q i) = ∑ j, f (costs b P Q j) := by
  rw [← mix_sum v b (fun j => f (costs b P Q j))]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← one_mul (f _),← overlap_sum (b := b) v i,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rcases (overlap_nonneg (b := b) v i j).eq_or_lt with h₀|h₀
  · rw [← h₀,zero_mul,zero_mul]
  rw [h.tight hv i j h₀]


theorem perm_of_sums {x y : ι → ℝ} (h : ∀ f : ℝ → ℝ, ∑ i, f (x i) = ∑ i, f (y i)) :
    ∃ σ : Equiv.Perm ι, x = y ∘ σ := by
  classical
  have he (a : ℝ) : Fintype.card {i // x i = a} = Fintype.card {i // y i = a} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hs := h (fun u => if u = a then 1 else 0)
    simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hs
    exact_mod_cast hs
  let e := fun a => Fintype.equivOfCardEq (he a)
  let σ := (Equiv.sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv y))
  exact ⟨σ,funext fun i => (e (x i) ⟨i,rfl⟩).property.symm⟩

variable {r e : ℕ}

theorem doubled_hist (θ : Coord r) (e : ℕ) (f : ℝ → ℝ) :
    ∑ i, f |doubled e θ i| = 2 * (∑ j, f |θ j|) + e * f 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [doubled,Sum.elim_inl,Sum.elim_inr,abs_neg,abs_zero,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,two_mul]
end Polar
end
end HeatKernel.ClassicalGroups
