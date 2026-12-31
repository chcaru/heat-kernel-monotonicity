/-
The two addition formulae with probability volume, in the dimension parameter of §10.
-/
import PolarHeat.RoundHarmonicDimensions
import PolarHeat.RoundTraceEquivalence

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

variable [Nontrivial V]

theorem addition {m : ℕ} (hd : finrank ℝ V = m+1) (hm : 2 ≤ m) :
    Reproduces (oneSpace V) first ∧ Reproduces (twoSpace V) second ∧
    (finrank ℝ (oneSpace V) : ℝ) = (m : ℝ)+1 ∧
    (finrank ℝ (twoSpace V) : ℝ) = (m : ℝ)*(m+3)/2 ∧
    ∀ x y : S V, first x y = ((m : ℝ)+1)*⟪x.val,y.val⟫ ∧
      second x y = ((m : ℝ)*(m+3)/2) * ((((m : ℝ)+1)*⟪x.val,y.val⟫^2-1)/m) := by
  have e : dimR V = (m : ℝ)+1 := by simp [dimR,hd]
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨first_projection,second_projection,first_rank.trans e,?_,fun x y => ?_⟩
  · rw [second_rank,e]
    ring
  simp only [first,second,Qc_apply,ContinuousMap.smul_apply,Xc_apply,smul_eq_mul,unit,one_pow,e,
    true_and]
  field_simp
  ring
end
end PolarHeat.Round.Harmonics
