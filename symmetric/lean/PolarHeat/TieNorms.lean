/-
Exact weighted square norms at the rank-three tie, uniform in positive multiplicity.
-/
import PolarHeat.ModeMeans

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable [FiniteDimensional ℝ V] {a b c x y : V} {F G : V → ℝ}
    {u v w t i j k l r m s : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {f : Fin 3 → V} {L : Submodule ℤ V} {e M : ℝ}
    {T : (V → ℝ) →ₗ[ℝ] ℝ}

variable (h : Setting r m s a b c R L) (p : Moments L R e G T M)
include h p


lemma odd_means : T (product a b c) = 0 ∧ T (vector a b c * product a b c) = 0 := by
  have ha := h.short
  have hb := h.middle
  have hq := (mul_eq_zero.mp (product_mean h p)).resolve_left (by positivity)
  have ht := mixed_mean h p
  rw [hq,mul_zero,add_zero] at ht
  exact ⟨hq,(mul_eq_zero.mp ht).resolve_left (by positivity)⟩

omit h p [FiniteDimensional ℝ V] in
lemma square_identity (a b c : V) : (8:ℝ) • (product a b c * product a b c) =
    1 + vector a b c + minor a b c + triple a b c := by
  ext1 x
  simp only [Pi.smul_apply,Pi.mul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul,
    product,spin,vector,sig,minor,tau,triple,top,Z,cos_two_mul]
  ring

lemma norms (hs : s = 1+2*m) :
    T (vector a b c) = -T 1 ∧
    3*(4*m+3)*(5*m+3)*T (product a b c * product a b c) = (m+1)*T 1 ∧
    (6*m+5)*(5*m+3)*(T (vector a b c * vector a b c)-T 1) = 16*(m+1)*T 1 := by
  subst s
  have hv := vector_mean h p
  have hv' : T (vector a b c) = -T 1 := by
    apply mul_left_cancel₀ (by have := h.middle;positivity : (6:ℝ)*(1+2*m) ≠ 0)
    linear_combination hv
  have hq := minor_mean h p
  have ht := triple_mean h p
  have hw := square_mean h p
  rw [hv'] at hq ht hw
  have hq' : (3+5*m)*T (minor a b c) = (1-m)*T 1 := by linear_combination hq / 4
  refine ⟨hv',?_,?_⟩
  · have hp := congrArg T (square_identity a b c)
    rw [map_smul,smul_eq_mul,map_add,map_add,map_add,hv',add_neg_cancel,zero_add] at hp
    linear_combination (3*(3+4*m)*(3+5*m)/8)*hp + ((3+5*m)/16)*ht +
      ((3*(3+4*m)-(1+2*m))/8)*hq'
  linear_combination ((3+5*m)/4)*hw + 4*hq'
end
end PolarHeat.ClassicalType.Band
