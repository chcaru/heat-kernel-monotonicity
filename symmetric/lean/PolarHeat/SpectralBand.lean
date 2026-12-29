/-
Each Laplace-level matrix coefficient has an exact finite cosine expansion with nonnegative weights.
-/
import PolarHeat.OrbitCharacter

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped ComplexConjugate
open Complex (I)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped RealInnerProductSpace

structure Band (V : Type) [NormedAddCommGroup V] where
  rate : ℝ
  modes : Finset (V → ℂ)
  w : (V → ℂ) → V
  c : (V → ℂ) → ℝ
  positive : ∀ i, 0 ≤ c i
  bound : ∀ i, ‖w i‖ ^ 2 ≤ rate

def Band.mass (B : Band V) := ∑ i ∈ B.modes, B.c i

def Band.value (B : Band V) (x : V) := ∑ i ∈ B.modes, B.c i * cos ⟪B.w i,x⟫

namespace Orbit

variable (A : Orbit V E) [FiniteDimensional ℝ V]
    {s : Finset (V → ℂ)} {a : ∀ χ, A.jointSpace χ} {y : E}

omit [FiniteDimensional ℝ V] in
lemma coordinate (hy : ∑ χ ∈ s, (a χ : E) = y) {χ : V → ℂ} (hi : χ ∈ s) :
    inner ℂ y (a χ : E) = ((‖(a χ : E)‖ ^ 2 : ℝ) : ℂ) := by
  rw [← hy,sum_inner,sum_eq_single_of_mem χ hi]
  · simp [inner_self_eq_norm_sq_to_K]
  intro ξ _ hξ
  exact A.orthogonal hξ _ _

lemma value (hy : ∑ χ ∈ s, (a χ : E) = y) (v : V) :
    (inner ℂ y (A.U v y)).re =
    ∑ χ ∈ s, ‖(a χ : E)‖ ^ 2 * cos ⟪A.frequency (a χ),v⟫ := by
  conv_lhs => arg 1; rhs; rw [← hy,map_sum]
  rw [inner_sum,Complex.re_sum]
  refine sum_congr rfl fun χ hχ => ?_
  rw [A.character (a χ).property,inner_smul_right,A.coordinate hy hχ,
    mul_comm,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,
    Complex.exp_ofReal_mul_I_re]

variable [FiniteDimensional ℂ E]

theorem decompose (y : E) {r : ℝ} (hr : 0 ≤ r) (he : A.Energy r) :
    ∃ B : Band V, B.rate = r ∧ B.mass = ‖y‖ ^ 2 ∧
      ∀ v, B.value v = (inner ℂ y (A.U v y)).re := by
  obtain ⟨s,a,hy⟩ := A.split y
  let B : Band V := ⟨r,s,fun χ => A.frequency (a χ),fun χ => ‖(a χ : E)‖ ^ 2,
    fun _ => sq_nonneg _,fun χ => A.freq_bound hr he (a χ).property⟩
  refine ⟨B,rfl,?_,fun v => (A.value hy v).symm⟩
  have hz := A.value hy 0
  have hp : inner ℂ y y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
  simpa only [B,Band.mass,A.zero,hp,Complex.ofReal_re,inner_zero_right,cos_zero,mul_one]
    using hz.symm

end Orbit
end
end PolarHeat
