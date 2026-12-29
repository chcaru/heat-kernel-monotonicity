/-
Linear tests of finite cosine spectra via distinct multiplicative characters; no integration or period basis.
-/
import PolarHeat.Layer
import Mathlib.LinearAlgebra.LinearIndependent.Basic

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


def wave (u x : V) : ℝ := cos (2*π*⟪u,x⟫)
def character (u : V) : Multiplicative V →* ℂ where
  toFun x := Complex.exp ((2*π*⟪u,x.toAdd⟫ : ℝ) * Complex.I)
  map_one' := by simp
  map_mul' := by intro a b;simp [inner_add_right,mul_add,add_mul,Complex.exp_add]

lemma faithful : Function.Injective (character (V := V)) := by
  intro u v he
  by_contra hn
  let x := (2 * ‖u-v‖^2)⁻¹ • (u-v)
  have ha : 2*π*⟪u,x⟫ - 2*π*⟪v,x⟫ = π := by
    rw [← mul_sub,← inner_sub_left]
    unfold x
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)
    field_simp
  have e : Complex.exp ((2*π*⟪u,x⟫ : ℝ) * Complex.I) =
      Complex.exp ((2*π*⟪v,x⟫ : ℝ) * Complex.I) :=
    DFunLike.congr_fun he (Multiplicative.ofAdd x)
  have h : Complex.exp ((π : ℂ) * Complex.I) = 1 := by
    rw [← ha,Complex.ofReal_sub,sub_mul,Complex.exp_sub,e,div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_pi_mul_I] at h
  norm_num at h

theorem test_characters (g : V → ℂ) :
    ∃ Φ : (Multiplicative V → ℂ) →ₗ[ℂ] ℂ, ∀ u, Φ (character u) = g u := by
  have a := (linearIndependent_monoidHom (Multiplicative V) ℂ).comp character faithful
  obtain ⟨Φ,h⟩ := ((Finsupp.linearCombination ℂ g).comp a.repr).exists_extend
  refine ⟨Φ,fun u => ?_⟩
  let f := fun w : V => ⇑(character w)
  let b : Submodule.span ℂ (Set.range f) := ⟨f u,Submodule.subset_span ⟨u,rfl⟩⟩
  have h' := LinearMap.congr_fun h b
  rw [LinearMap.comp_apply,LinearMap.comp_apply,a.repr_eq_single u _ rfl,
    Finsupp.linearCombination_single,one_smul] at h'
  exact h'
end
end PolarHeat.Harmonic
