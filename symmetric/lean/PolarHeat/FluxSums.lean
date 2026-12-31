/-
Divergence is additive almost everywhere for finite families of locally Lipschitz fields.
-/
import PolarHeat.LipschitzIntegration

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : V → ℝ}

local notation "ι" => Fin (Module.finrank ℝ V)
local notation "e" => stdOrthonormalBasis ℝ V
open Stratum

variable {J : Type} [Fintype J] {U : J → V → V}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma sum_lip (h : ∀ j, LocallyLipschitz (U j)) :
    LocallyLipschitz (fun x => ∑ j, U j x) := by
  classical
  induction (univ : Finset J) using Finset.induction_on with
  | empty => simp only [sum_empty];exact LocallyLipschitz.const _
  | @insert j S hj ih =>
    simp only [sum_insert hj]
    exact (h j).add ih

lemma divergence_sum (h : ∀ j, LocallyLipschitz (U j)) :
    ∀ᵐ x ∂(volume : Measure V),
      divergence (fun y => ∑ j, U j y) x = ∑ j, divergence (U j) x := by
  have hd (j) (i : ι) := ae_deriv (lip_pair (h j) (e i))
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (hd j))] with x hx
  unfold divergence
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_inner]
  have he (j) (_ : j ∈ univ) := fixed_line (hx j i) (e i)
  rw [(HasDerivAt.fun_sum he).deriv]
  exact sum_congr rfl fun j hj => (he j hj).deriv.symm

end
end PolarHeat.Chamber
