/-
Uniform approximation of the conjugate detects the full weighted norm from a single level.
-/
import PolarHeat.PolynomialTests

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

namespace Average
variable (b : Average L μ K)
include b

omit [FiniteDimensional ℝ V] in
theorem approximate_zero (hf : Continuous F) (hg : Continuous G)
    (h : ∀ ε : ℝ, 0 < ε → ∃ H : V → ℂ,
      Continuous H ∧ pair μ R n F H = 0 ∧ ∀ x, ‖G x - H x‖ ≤ ε) :
    pair μ R n F G = 0 := by
  have hc := (Complex.continuous_ofReal.comp (jac_limited R n).1).mul hf
  obtain ⟨B,hB⟩ := b.compact.exists_bound_of_continuousOn hc.continuousOn
  let C := max B 1
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨H,hH,ha,hh⟩ := h (ε/C) (div_pos hε hp)
  have he : pair μ R n F G =
      ∫ x, (jac R n x : ℂ) * F x * (G x - H x) ∂μ := by
    simp only [mul_sub]
    rw [integral_sub (b.integrable_pair hf hg) (b.integrable_pair hf hH)]
    exact (sub_eq_self.mpr ha).symm
  rw [he,zero_add,← mul_one ε,← probReal_univ (μ := μ)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [b.carries] with x hx
  rw [norm_mul]
  exact (mul_le_mul ((hB x hx).trans (le_max_left _ _)) (hh x)
    (norm_nonneg _) hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')

variable [Fintype (group R)]

theorem norm_zero (p : CentralForm R L) (f : Dynkin.Oriented R q) (hn : Natural R n)
    [DiscreteTopology L] [IsZLattice ℝ L] (P : Family R L q) (hf : ComplexEigen R L t F)
    (h : ∀ i : Level R L q t, pair μ R n F (P.poly i.val) = 0) :
    pair μ R n F (fun x => star (F x)) = 0 := by
  apply b.approximate_zero hf.cont hf.cont.star
  intro ε hε
  obtain ⟨H,hH,he⟩ := P.uniform p f hf.cont.star
    (fun x z hz => congrArg star (hf.periods x z hz)) (fun k x => congrArg star (hf.inv k x)) hε
  exact ⟨H,(b.all_levels p hn P hf h hH).1,(b.all_levels p hn P hf h hH).2,he⟩

end Average

end
end PolarHeat.Harmonic
