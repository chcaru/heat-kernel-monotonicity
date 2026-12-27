/-
The heat kernel with arbitrary pole. Its characterization uses the
matrix heat equation and weak convergence against continuous Haar tests.
The full convolution identity follows by translation.
-/
import MatrixHeat.Rapid

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open MeasureTheory Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {ι : Type} [Fintype ι] {B : ι → Mat n} {h : Frame B}
    {K : ℝ → SU n → ℝ} {hn : 0 < n} {s : ℝ} {a : SU n}

def heat (t : ℝ) (a x : SU n) := density t (a⁻¹*x)

structure From (hn : 0 < n) (h : Frame B) (a : SU n)
    (K : ℝ → SU n → ℝ) : Prop extends Equation h K where
  source : ∀ f : SU n → ℝ, Continuous f →
    Tendsto (fun t => ∫ g, K t g * f g ∂haar hn) (𝓝[>] 0) (𝓝 (f a))

theorem heat_from (hn : 0 < n) (h : Frame B) (a : SU n) :
    From hn h a (fun t => heat t a) := by
  refine ⟨(equation hn h).translate a⁻¹,?_⟩
  intro f hf
  have hl := haar_source hn (hf.comp (continuous_const.mul continuous_id : Continuous
    (fun g : SU n => a*g)))
  simp only [Function.comp_apply,Pi.mul_apply,mul_one,smul_eq_mul] at hl
  refine hl.congr fun t => ?_
  rw [← integral_mul_left_eq_self (μ := haar hn) (fun g => heat t a g * f g) a]
  simp only [heat,inv_mul_cancel_left]

theorem From.unique (hk : From hn h a K) (ht : 0 < t) : K t = heat t a := by
  have hu : Fundamental hn h (translate a K) := by
    refine ⟨hk.toEquation.translate a,?_⟩
    intro f hf
    have hl := hk.source _ (hf.comp (continuous_const.mul continuous_id : Continuous
      (fun g : SU n => a⁻¹*g)))
    simp only [Function.comp_apply,Pi.mul_apply,inv_mul_cancel] at hl
    refine hl.congr fun s => ?_
    rw [← integral_mul_left_eq_self (μ := haar hn)
      (fun g => K s g * f (a⁻¹*g)) a]
    simp only [inv_mul_cancel_left,translate]
  funext x
  simpa only [translate,mul_inv_cancel_left,heat] using congrFun (hu.unique ht) (a⁻¹*x)

theorem heat_pos (hn : 0 < n) (ht : 0 < t) (a x : SU n) : 0 < heat t a x :=
  density_pos hn ht _

theorem heat_symm (hn : 0 < n) (ht : 0 < t) (a x : SU n) : heat t a x = heat t x a := by
  rw [heat,heat,← inversion hn ht (a⁻¹*x),mul_inv_rev,inv_inv]

theorem heat_mass (hn : 0 < n) (ht : 0 < t) (a : SU n) :
    (∫ x, heat t a x ∂haar hn) = 1 :=
  (integral_mul_left_eq_self (density t) a⁻¹ (μ := haar hn)).trans (haar_mass hn ht)

theorem heat_convolution (hn : 0 < n) (hs : 0 < s) (ht : 0 < t) (a b : SU n) :
    (∫ x, heat s a x * heat t x b ∂haar hn) = heat (s+t) a b := by
  rw [← integral_mul_left_eq_self (μ := haar hn)
    (fun x => heat s a x * heat t x b) a]
  simpa only [heat,inv_mul_cancel_left,mul_inv_rev,mul_assoc] using
    semigroup hn hs ht (a⁻¹*b)

end
end HeatKernel.FirstFoot.MatrixHeat
