/-
On an invariant eigenspace, testing just the corresponding finite level tests the full polynomial span.
-/
import PolarHeat.ComplexOrthogonality
import PolarHeat.OrbitalDensity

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

omit [FiniteDimensional ℝ V] [BorelSpace V] [IsProbabilityMeasure μ] in
lemma pair_scale (c : ℂ) (F G : V → ℂ) : pair μ R n F (c • G) = c * pair μ R n F G := by
  rw [pair,pair,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

namespace Average
variable (b : Average L μ K)
include b

omit [FiniteDimensional ℝ V] in
lemma pair_add {H : V → ℂ} (hf : Continuous F) (hg : Continuous G) (hh : Continuous H) :
    pair μ R n F (G+H) = pair μ R n F G + pair μ R n F H := by
  simp only [pair,Pi.add_apply,mul_add]
  rw [integral_add (b.integrable_pair hf hg) (b.integrable_pair hf hh)]

variable [Fintype (group R)]

theorem all_levels (p : CentralForm R L) (hn : Natural R n)
    (P : Family R L q) (hf : ComplexEigen R L t F)
    (h : ∀ i : Level R L q t, pair μ R n F (P.poly i.val) = 0)
    (hg : G ∈ P.span) : Continuous G ∧ pair μ R n F G = 0 := by
  induction hg using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨x,hx,rfl⟩ := hy
    have hu : ComplexEigen R L (rate (energy R x)) (P.poly x) := P.member p hx
    refine ⟨hu.cont,?_⟩
    by_cases ht : rate (energy R x) = t
    · exact h ⟨x,hx,ht⟩
    exact b.orthogonal_eigen p hn hf hu (Ne.symm ht)
  | zero => exact ⟨continuous_const,by simp [pair]⟩
  | add _ _ _ _ a c =>
    exact ⟨a.1.add c.1,by rw [b.pair_add hf.cont a.1 c.1,a.2,c.2,add_zero]⟩
  | smul c _ _ i => exact ⟨continuous_const.smul i.1,by rw [pair_scale,i.2,mul_zero]⟩

end Average

end
end PolarHeat.Harmonic
