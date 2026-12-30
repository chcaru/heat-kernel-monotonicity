/-
Identify the oriented wall shift with the iterated derivative of the logarithmic product.
-/
import PolarHeat.StratumFormula

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

lemma linear_derivative (a x v : V) :
    HasDerivAt (fun t : ℝ => ⟪a,x + t • v⟫) ⟪a,v⟫ 0 := by
  simp only [inner_add_right, real_inner_smul_right]
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ⟪a,v⟫).const_add ⟪a,x⟫

lemma log_first (R : ι → Factor V) (q x d : V)
    (h : ∀ i, ⟪(R i).a,q⟫ ≠ 0 → ⟪(R i).a,x⟫ ≠ 0) :
    deriv (fun t : ℝ => logProduct R q (x + t • d)) 0 =
      ∑ i ∈ univ.filter (fun i => ⟪(R i).a,q⟫ ≠ 0),
        (R i).m / 2 * ⟪(R i).a,d⟫ / ⟪(R i).a,x⟫ := by
  apply HasDerivAt.deriv
  simp only [logProduct,Real.log_abs]
  apply HasDerivAt.fun_sum
  intro i hi
  have hh := h i (mem_filter.mp hi).2
  simpa only [zero_smul,add_zero,mul_div_assoc] using
    ((linear_derivative (R i).a x d).log (by simpa)).const_mul ((R i).m / 2)

theorem log_mixed (R : ι → Factor V) (q d v : V) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => logProduct R q (q + s • v + t • d)) 0) 0 =
      linearTerm R q d v := by
  have he : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, ⟪(R i).a,q⟫ ≠ 0 → ⟪(R i).a,q+s • v⟫ ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : ⟪(R i).a,q⟫ = 0
    · simp [h]
    exact ((linear_derivative (R i).a q v).continuousAt.eventually_ne
      (by simpa)).mono fun _ hn _ => hn
  apply HasDerivAt.deriv
  unfold linearTerm
  let I := univ.filter fun i => ⟪(R i).a,q⟫ ≠ 0
  rw [← sum_subset (s₁ := I) (subset_univ _) (by
    intro i _ hi
    have hz : ⟪(R i).a,q⟫ = 0 := by simpa [I] using hi
    simp [hz])]
  refine HasDerivAt.congr_of_eventuallyEq (f := fun s : ℝ =>
    ∑ i ∈ I, (R i).m / 2 * ⟪(R i).a,d⟫ / ⟪(R i).a,q+s • v⟫) ?_
    (he.mono (fun s hs => log_first R q _ d hs))
  apply HasDerivAt.fun_sum
  intro i hi
  have hh := (mem_filter.mp hi).2
  simpa [neg_div,neg_mul] using!
    (hasDerivAt_const (0:ℝ) ((R i).m/2 * ⟪(R i).a,d⟫)).div
      (linear_derivative (R i).a q v) (by simpa)

theorem shift_mixed (R : ι → Factor V) (q d : V) :
    shift R q d = ∑ i ∈ walls R q, (R i).m * ⟪(R i).a,q⟫ *
      deriv (fun s : ℝ => deriv (fun t : ℝ =>
        logProduct R q (q + s • (R i).a + t • d)) 0) 0 := by simp only [shift,log_mixed]
end
end PolarHeat.Stratum
