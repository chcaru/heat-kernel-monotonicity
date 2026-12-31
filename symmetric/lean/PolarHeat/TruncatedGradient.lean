/-
The derivative of a scalar positive part agrees with the derivative on its positive set and vanishes on its complement almost everywhere.
-/
import PolarHeat.ChamberDivergence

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

def plus (f : V → ℝ) (x : V) : ℝ := max 0 (f x)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma plus_chain (hf : Continuous f) (x v : V) :
    fderiv ℝ (plus f) x v * fderiv ℝ f x v = (fderiv ℝ (plus f) x v)^2 := by
  by_cases hx : 0 < f x
  · have he : plus f =ᶠ[𝓝 x] f := by
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hx)] with y hy using
        max_eq_right hy.le
    rw [he.fderiv_eq,sq]
  have hm : IsLocalMin (plus f) x := by
    filter_upwards with y
    exact (max_eq_left (le_of_not_gt hx)).le.trans (le_max_left _ _)
  rw [hm.fderiv_eq_zero]
  simp

lemma plus_deriv (hf : ContDiff ℝ ∞ f) :
    ∀ᵐ x ∂(volume : Measure V), DifferentiableAt ℝ (plus f) x :=
  ae_deriv (((hf.of_le (by decide : (1:WithTop ℕ∞) ≤ ∞)).locallyLipschitz).const_max 0)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma lip_smul {g : V → V} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x • g x) := by
  have hd : ContDiff ℝ 1 (fun p : ℝ × V => p.1 • p.2) := contDiff_fst.smul contDiff_snd
  exact hd.locallyLipschitz.comp (hf.prodMk hg)

end
end PolarHeat.Chamber
