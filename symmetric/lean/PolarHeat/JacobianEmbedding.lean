/-
Complex linear lift of a space of continuous functions into the polar L² model.
-/
import PolarHeat.JacobianSpace

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
open scoped InnerProductSpace
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

namespace Average
variable (b : Average L μ K)
include b

lemma lift_add (R : ι → Factor V) (n : ι → ℕ) (hf : Continuous F) (hg : Continuous G) :
    b.lift R n (F+G) (hf.add hg) = b.lift R n F hf + b.lift R n G hg := by
  apply Lp.ext
  filter_upwards [b.lifted R n (show Continuous (F+G) from hf.add hg),b.lifted R n hf,
    b.lifted R n hg,Lp.coeFn_add (b.lift R n F hf) (b.lift R n G hg)] with x ha hb hc hd
  rw [ha,hd,Pi.add_apply,Pi.add_apply,hb,hc,mul_add]

lemma lift_smul (R : ι → Factor V) (n : ι → ℕ) (hf : Continuous F) (c : ℂ) :
    b.lift R n (c • F) (continuous_const.smul hf) = c • b.lift R n F hf := by
  apply Lp.ext
  filter_upwards [b.lifted R n (show Continuous (c • F) from continuous_const.smul hf),
    b.lifted R n hf,Lp.coeFn_smul c (b.lift R n F hf)] with x ha hb hc
  rw [ha,hc,Pi.smul_apply,Pi.smul_apply,hb,smul_eq_mul,smul_eq_mul,mul_left_comm]

def embed (R : ι → Factor V) (n : ι → ℕ) (S : Submodule ℂ (V → ℂ))
    (h : ∀ F ∈ S, Continuous F) : S →ₗ[ℂ] Lp ℂ 2 μ where
  toFun F := b.lift R n F.val (h _ F.property)
  map_add' F G := b.lift_add R n (h _ F.property) (h _ G.property)
  map_smul' c F := b.lift_smul R n (h _ F.property) c

end Average

end
end PolarHeat.Harmonic
