/-
An algebraic probe reads any even real weight from a finite cosine polynomial.
-/
import PolarHeat.DistinctWaves

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


omit [InnerProductSpace ℝ V] in
def complexify (V : Type) : (V → ℝ) →ₗ[ℝ] Multiplicative V → ℂ where
  toFun f x := (f x.toAdd : ℂ)
  map_add' f g := by ext1 x; simp
  map_smul' a f := by ext1 x; simp [Complex.real_smul]

lemma double_wave (u : V) : (2 : ℂ) • complexify V (wave u) = character u + character (-u) := by
  ext1 x
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,complexify,LinearMap.coe_mk,AddHom.coe_mk,
    character,MonoidHom.coe_mk,OneHom.coe_mk,wave,inner_neg_left,mul_neg,Complex.ofReal_neg,
    Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos]
  ring

theorem probe {g : V → ℝ} (h : Function.Even g) :
    ∃ T : (V → ℝ) →ₗ[ℝ] ℝ, ∀ u, T (wave u) = g u := by
  obtain ⟨Φ,hΦ⟩ := test_characters (fun u => (g u : ℂ))
  refine ⟨Complex.reCLM.toLinearMap.comp ((Φ.restrictScalars ℝ).comp (complexify V)),fun u => ?_⟩
  have e : Φ (complexify V (wave u)) = g u := by
    have ee := congrArg Φ (double_wave u)
    rw [map_smul,map_add,hΦ,hΦ,h u,smul_eq_mul,← two_mul] at ee
    exact mul_left_cancel₀ two_ne_zero ee
  change (Φ (complexify V (wave u))).re = g u
  rw [e,Complex.ofReal_re]
end
end PolarHeat.Harmonic
