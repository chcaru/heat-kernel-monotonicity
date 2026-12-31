/-
For a functional on continuous real tests the value on the unit controls positivity.
-/
import PolarHeat.SymmetricProbe
import PolarHeat.InvariantFunctional

open MeasureTheory Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X : Type} [MetricSpace X] {d t : ℝ} {x y : X}

variable [CompactSpace X] {l : StrongDual ℝ C(X,ℝ)} {f g : C(X,ℝ)}

def Positive (l : StrongDual ℝ C(X,ℝ)) := ‖l‖ ≤ l 1

theorem Positive.nonneg (h : Positive l) (hf : ∀ x, 0 ≤ f x) : 0 ≤ l f := by
  have hb : ‖‖f‖ • (1:C(X,ℝ)) - f‖ ≤ ‖f‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
    have he := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs,abs_of_nonneg (hf x)] at he
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr he)]
    exact sub_le_self _ (hf x)
  have e := (l.le_opNorm (‖f‖ • (1:C(X,ℝ)) - f)).trans
    (mul_le_mul h hb (norm_nonneg _) ((norm_nonneg l).trans h))
  rw [map_sub,map_smul,smul_eq_mul,Real.norm_eq_abs] at e
  linarith only [(le_abs_self _).trans e]

theorem Positive.mono (h : Positive l) (he : ∀ x, f x ≤ g x) : l f ≤ l g := by
  have e := h.nonneg (f:=g-f) fun x => sub_nonneg.mpr (he x)
  rwa [map_sub,sub_nonneg] at e

theorem positive_eval (x : X) : Positive (ContinuousMap.evalCLM ℝ (M:=ℝ) x) := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact f.norm_coe_le_norm x

end
end PolarHeat.Riemann.Diffusion
