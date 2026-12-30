/-
Variation of the determinant at the identity, including dimension zero.
-/
import PolarHeat.MetricContraction
import Mathlib.Analysis.Calculus.Deriv.Mul

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section
namespace Flux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E} {f u : E → ℝ}

theorem det_identity {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ℝ → Matrix ι ι ℝ) (D : ι → ι → ℝ) (h : B 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => B t i j) (D i j) 0) :
    HasDerivAt (fun t => (B t).det) (∑ i, D i i) 0 := by
  have hh := HasDerivAt.fun_sum (u := univ) (fun σ (_ : σ ∈ (univ : Finset (Equiv.Perm ι))) =>
    (HasDerivAt.fun_finsetProd (u := univ) fun j _ => hd (σ j) j).const_mul
      ((Equiv.Perm.sign σ : ℤ) : ℝ))
  simp only [h,smul_eq_mul] at hh
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm ι) (mem_univ _)] at hh
  · simp only [Equiv.Perm.one_apply,one_mul,map_one,Units.val_one,Int.cast_one] at hh
    have he (i : ι) : (∏ j ∈ univ.erase i, (1 : Matrix ι ι ℝ) j j) = 1 := by simp
    change HasDerivAt _ (∑ i, (∏ j ∈ univ.erase i, (1 : Matrix ι ι ℝ) j j) * D i i) 0 at hh
    simpa only [Matrix.det_apply',he,one_mul] using hh
  intro σ _ hn
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro i _
  obtain ⟨j,hj,hne⟩ : ∃ j, j ≠ i ∧ σ j ≠ j := by
    by_contra! hfix
    apply hn
    ext j
    by_cases hji : j = i
    · subst j
      by_contra hp
      exact hp (σ.injective (hfix _ hp))
    exact hfix j hji
  apply mul_eq_zero_of_left
  exact prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ _⟩) (Matrix.one_apply_ne hne)
end Flux
end
end PolarHeat.Geometry
