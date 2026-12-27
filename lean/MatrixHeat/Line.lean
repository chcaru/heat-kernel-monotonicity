/-
Normal convergence on a complex line allows ordinary first and
second derivatives to pass through the sum, with absolute convergence
of both differentiated sums.
-/
import MatrixHeat.Normal
import FirstFoot.WeylPolynomial
import Mathlib.Analysis.Complex.RealDeriv

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Metric

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {ι : Type} {f : ι → ℂ → ℂ} {z : ℂ}

def LocalSeries (f : ι → ℂ → ℂ) (z : ℂ) : Prop :=
  (∀ i, Differentiable ℂ (f i)) ∧
  ∃ r : ℝ, 0 < r ∧ ∃ w : ι → ℝ, Summable w ∧ ∀ i, ∀ y ∈ ball z r, ‖f i y‖ ≤ w i

theorem LocalSeries.diff (h : LocalSeries f z) :
    LocalSeries (fun i => deriv (f i)) z ∧
    ∀ᶠ y in 𝓝 z, HasSum (fun i => deriv (f i) y) (deriv (fun x => ∑' i, f i x) y) ∧
      HasDerivAt (fun x => ∑' i, f i x) (∑' i, deriv (f i) y) y := by
  obtain ⟨hd,r,hr,w,hw,hb⟩ := h
  have hdb : ∀ i, ∀ y ∈ ball z (r/2), ‖deriv (f i) y‖ ≤ (w i+w i)/(r/2) := by
    simp only [norm_deriv_eq_norm_fderiv]
    exact smaller_bound hd hr hb
  have hds := (hw.add hw).div_const (r/2)
  have hs : Summable fun i => f i z :=
    .of_norm_bounded hw (fun i => hb i z (mem_ball_self hr))
  refine ⟨⟨fun i => (hd i).deriv,r/2,half_pos hr,_,hds,hdb⟩,?_⟩
  filter_upwards [ball_mem_nhds z (half_pos hr)] with y hy
  have hsum := hasDerivAt_tsum_of_isPreconnected (g := f) (g' := fun i => deriv (f i))
    hds isOpen_ball (convex_ball z (r/2)).isPreconnected
    (fun i x _ => (hd i x).hasDerivAt) hdb (mem_ball_self (half_pos hr)) hs hy
  refine ⟨?_,hsum⟩
  rw [hsum.deriv]
  exact (Summable.of_norm_bounded hds fun i => hdb i y hy).hasSum

theorem LocalSeries.real_deriv (h : LocalSeries f (t:ℂ)) :
    HasSum (fun i => deriv (fun y : ℝ => f i y) t)
      (deriv (fun y : ℝ => ∑' i, f i y) t) ∧
    DifferentiableAt ℝ (fun y : ℝ => ∑' i, f i y) t := by
  have hd := h.diff.2.self_of_nhds
  have he (i : ι) : deriv (fun y : ℝ => f i y) t = deriv (f i) (t:ℂ) :=
    (h.1 i (t:ℂ)).hasDerivAt.comp_ofReal.deriv
  simp only [he,hd.2.comp_ofReal.deriv]
  exact ⟨hd.1.summable.hasSum,hd.2.comp_ofReal.differentiableAt⟩

theorem LocalSeries.real_second (h : LocalSeries f (t:ℂ)) :
    HasSum (fun i => iteratedDeriv 2 (fun y : ℝ => f i y) t)
      (iteratedDeriv 2 (fun y : ℝ => ∑' i, f i y) t) := by
  have hi (i : ι) : deriv (fun y : ℝ => f i y) = fun y : ℝ => deriv (f i) (y:ℂ) :=
    funext fun y => (h.1 i (y:ℂ)).hasDerivAt.comp_ofReal.deriv
  have he : deriv (fun y : ℝ => ∑' i, f i y) =ᶠ[𝓝 t]
      fun y : ℝ => ∑' i, deriv (f i) (y:ℂ) := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually h.diff.2] with y hy
    exact hy.2.comp_ofReal.deriv
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,hi,he.deriv_eq]
  exact h.diff.1.real_deriv.1

end
end HeatKernel.FirstFoot.MatrixHeat
