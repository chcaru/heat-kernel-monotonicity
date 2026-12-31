/-
Local Lipschitz regularity of the weighted current, including across density zeros.
-/
import PolarHeat.TruncatedGradient
import PolarHeat.PolarDivergence
import PolarHeat.JacobianControl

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

open Harmonic
variable {κ : Type} [Fintype κ] {R : κ → Factor V} {n : κ → ℕ}

omit [MeasurableSpace V] [BorelSpace V] in
lemma jac_lip (R : κ → Factor V) (n : κ → ℕ) : LocallyLipschitz (jac R n) := by
  intro x
  obtain ⟨C,hC,h⟩ := (jac_limited R n).2 _ (isCompact_closedBall x 1)
  refine ⟨⟨C,hC⟩,closedBall x 1,closedBall_mem_nhds x one_pos,?_⟩
  exact LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
    rw [dist_eq_norm,dist_eq_norm]
    exact h _ ha _ hb

omit [MeasurableSpace V] [BorelSpace V] in
lemma grad_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradV f) :=
  (InnerProductSpace.toDual ℝ V).symm.contDiff.comp (hf.fderiv_right (by simp))

def current (R : κ → Factor V) (n : κ → ℕ) (f : V → ℝ) (x : V) :=
  (jac R n x * plus f x) • gradV f x

omit [MeasurableSpace V] [BorelSpace V] in
lemma current_lip (R : κ → Factor V) (n : κ → ℕ) (hf : ContDiff ℝ ∞ f) :
    LocallyLipschitz (current R n f) :=
  lip_smul (lip_mul (jac_lip R n) (((hf.of_le (by decide : (1:WithTop ℕ∞) ≤ ∞)).locallyLipschitz).const_max 0))
    (((grad_smooth hf).of_le (by decide : (1:WithTop ℕ∞) ≤ ∞)).locallyLipschitz)

end
end PolarHeat.Chamber
