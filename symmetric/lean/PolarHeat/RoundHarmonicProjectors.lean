/-
Reproducing projections for linear and trace-free quadratic spherical harmonics.
-/
import PolarHeat.RoundLowSpaces

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

variable [Nontrivial V]

variable {W : Submodule ℝ C(S V,ℝ)} {K : S V → C(S V,ℝ)}

structure Reproduces (W : Submodule ℝ C(S V,ℝ)) (K : S V → C(S V,ℝ)) : Prop where
  cont : Continuous (fun p : S V × S V => K p.1 p.2)
  mem : ∀ x, K x ∈ W
  flip : ∀ x y, K x y = K y x
  reproduces : ∀ x, ∀ f ∈ W, mean (K x * f) = f x

def first (x : S V) := dimR V • Xc x.val
def second (x : S V) := ((dimR V + 2)/2) • Qc x.val

theorem first_projection : Reproduces (oneSpace V) first := by
  constructor
  · simp only [first,ContinuousMap.smul_apply,smul_eq_mul,Xc_apply]
    fun_prop
  · exact fun x => (oneSpace V).smul_mem _ (LinearMap.mem_range_self _ _)
  · intro x y
    simp only [first,ContinuousMap.smul_apply,smul_eq_mul,Xc_apply,real_inner_comm x.val y.val]
  rintro x _ ⟨v,rfl⟩
  rw [first,smul_mul_assoc,map_smul,smul_eq_mul,mean_pair,Xc_apply,real_inner_comm]

theorem second_projection : Reproduces (twoSpace V) second := by
  constructor
  · simp only [second,ContinuousMap.smul_apply,smul_eq_mul,Qc_apply,unit]
    fun_prop
  · exact fun x => (twoSpace V).smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
  · intro x y
    simp only [second,ContinuousMap.smul_apply,smul_eq_mul,Qc_apply,unit,real_inner_comm x.val y.val]
  intro x f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v,rfl⟩ := hf
    rw [second,smul_mul_assoc,map_smul,smul_eq_mul,mean_quadratic,Qc_apply,unit,one_pow,
      one_mul,real_inner_comm]
  | zero => simp
  | add u v _ _ hu hv => rw [mul_add,map_add,hu,hv]; rfl
  | smul r u _ hu => rw [mul_smul_comm,map_smul,hu]; rfl

end
end PolarHeat.Round.Harmonics
