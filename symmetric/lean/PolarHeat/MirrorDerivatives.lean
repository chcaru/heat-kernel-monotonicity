/-
Evenness across an affine wall implies vanishing normal derivative and vanishing mixed normal-tangential Hessian at every wall point.
-/
import PolarHeat.TransitionBand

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

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma mirror_zero (hf : Differentiable ℝ f) (hm : ∀ y, f (w.flip y) = f y)
    (hx : ⟪w.n,x⟫ = w.cut) : fderiv ℝ f x w.n = 0 := by
  by_cases hn : w.n = 0
  · simp [hn]
  have hr : w.linear w.n = -w.n := by
    rw [w.linear_eq,real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)),two_smul]
    abel
  have he (t : ℝ) : f (x+t • (-w.n)) = f (x+t • w.n) := by
    have hb := hm (x+t • w.n)
    rw [Mirror.flip,map_add,map_smul,hr,add_right_comm,← Mirror.flip,w.fixes x hx] at hb
    exact hb
  have hh := (fixed_line (hf x) w.n).unique
    ((fixed_line (hf x) (-w.n)).congr_of_eventuallyEq (Eventually.of_forall fun t => (he t).symm))
  rw [map_neg] at hh
  linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma mirror_second (hf : ContDiff ℝ ∞ f) (hm : ∀ y, f (w.flip y) = f y)
    (hx : ⟪w.n,x⟫ = w.cut) (hv : ⟪w.n,v⟫ = 0) : second f x w.n v = 0 := by
  have h (t : ℝ) : fderiv ℝ f (x+t • v) w.n = 0 :=
    mirror_zero (hf.differentiable (by simp)) hm
      (by rw [inner_add_right,real_inner_smul_right,hv,mul_zero,add_zero,hx])
  rw [show second f x w.n v = second f x v w.n from
    hf.contDiffAt.isSymmSndFDerivAt (by simp; decide) _ _]
  exact (fixed_second (hf.of_le (by decide)) x v w.n).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall h))

end
end PolarHeat.Chamber
