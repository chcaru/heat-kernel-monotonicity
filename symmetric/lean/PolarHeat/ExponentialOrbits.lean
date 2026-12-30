/-
The complex orbit sum in the paper counts each exponential once.
-/
import PolarHeat.DistinctOrbit
import PolarHeat.OrbitEigenfunctions

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

variable {S : Set V} {A B C D : Functional V}

variable {θ : ℝ}

def exponential (v x : V) : ℂ :=
  Complex.exp ((2 * π * ⟪v,x⟫ : ℝ) * Complex.I)

def orbitSum (R : ι → Factor V) [Finite (group R)] (v : V) : V → ℂ :=
  ∑ x ∈ orbitSet R v, exponential x

lemma exp_re (u x : V) : (exponential u x).re = tone 0 u x := by
  rw [exponential,Complex.exp_ofReal_mul_I_re,tone,sub_zero]

lemma exp_im (u x : V) : (exponential u x).im = tone (π/2) u x := by
  rw [exponential,Complex.exp_ofReal_mul_I_im,tone,Real.cos_sub_pi_div_two]

theorem orbit_series (u : V) :
    ((orbitSet R u).card:ℝ) • series (average R u) = orbitSum R u := by
  funext x
  apply Complex.ext
  · rw [Pi.smul_apply,Complex.smul_re,smul_eq_mul,orbitSum,Finset.sum_apply,Complex.re_sum]
    simp only [series,evaluate,exp_re]
    exact distinct_average _ _
  rw [Pi.smul_apply,Complex.smul_im,smul_eq_mul,orbitSum,Finset.sum_apply,Complex.im_sum]
  simp only [series,evaluate,exp_im]
  exact distinct_average _ _

lemma series_zero : series (0 : Functional V) = 0 := by
  funext x
  apply Complex.ext <;> rfl

lemma series_add (A B : Functional V) : series (A+B) = series A + series B := by
  funext x
  apply Complex.ext <;> rfl

lemma series_scale (t : ℝ) (A : Functional V) : series (t • A) = t • series A := by
  funext x
  apply Complex.ext <;> simp [series,evaluate]

end
end PolarHeat.Harmonic
