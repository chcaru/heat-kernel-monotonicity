/-
Uniqueness of the heat evolution for a single character moment.
Only a right-hand initial limit is required.
-/
import FirstFoot.WeylHeat
import Mathlib.Analysis.Calculus.MeanValue

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

theorem evolution {M : ℝ → ℂ} {p : Fin n → ℤ}
    (h₀ : Tendsto M (𝓝[>] 0) (𝓝 (character 0 p)))
    (h : ∀ s : ℝ, 0 < s → HasDerivAt M (-(casimir p:ℂ) * M s) s)
    (ht : 0 < t) : M t = weight t p := by
  let g := fun s : ℝ => (Real.exp (s * casimir p):ℂ)
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt (fun r => g r * M r) 0 s := by
    have hg := ((hasDerivAt_id' s).mul_const (casimir p)).exp.ofReal_comp
    refine (hg.mul (h s hs)).congr_deriv ?_
    push_cast
    ring
  have hc : DifferentiableOn ℝ (fun r => g r * M r) (Set.Ioi 0) :=
    fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  have hz : Set.EqOn (deriv (fun r => g r * M r)) 0 (Set.Ioi 0) :=
    fun s hs => (hd s hs).deriv
  have hg : Continuous g := by unfold g; fun_prop
  have hlim := Tendsto.mul (hg.continuousAt.continuousWithinAt :
    Tendsto g (𝓝[>] 0) (𝓝 (g 0))) h₀
  have he : g t * M t = g 0 * character 0 p := by
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hc hz ht hs
  have hne : g t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  apply mul_left_cancel₀ hne
  rw [he,weight,character_origin]
  simp only [g,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,neg_mul,
    mul_left_comm _ (dimension p),← Complex.ofReal_mul,← Real.exp_add,add_neg_cancel,mul_one]

end
end HeatKernel.FirstFoot.Weyl
