/-
Constant shifts and positive rescalings on the punctured group
preserve the linear bounds. In particular the same list works for
ordinary finite averages and for all inverse powers.
-/
import CommonRay.Straight
import CommonRay.MixWedge
import CommonRay.Fractional

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {ν : Measure ℝ} {ι : Type} {F : ι → SU (d+2) → ℝ} {w : ι → ℝ}

theorem Terminal.affine {f g : SU (d+2) → ℝ} {A C : ℝ}
    (hf : Terminal d (fun _ : Unit => f) (fun _ => 1)) (ha : 0 < A)
    (he : ∀ x, x ≠ 1 → g x = A * f x + C) :
    Terminal d (fun _ : Unit => g) (fun _ => 1) := by
  obtain ⟨c,hc,B,hB,hh⟩ := hf
  refine ⟨A*c,mul_pos ha hc,B,hB,?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with y hy hp
  refine ⟨hy.1,hy.2.1,fun _ r hr => ?_⟩
  have hd := hy.2.2 () r hr
  have hp' : 0 < projection d-y := sub_pos.mpr hp
  have hj := (mul_pos (mul_pos hc hp') zero_lt_one).trans_le hd
  have ht := ((differentiableAt_of_deriv_ne_zero hj.ne').hasDerivAt.const_mul A).add_const C
  have hn := (ray_cont (axis_tangent d y).path).continuousAt.eventually_ne
    (onAxis_ne d hy.1 ⟨hy.2.1.trans_le hr.1,hr.2⟩)
  have he' : (fun s => g (onAxis d y s)) =ᶠ[𝓝 r] fun s => A * f (onAxis d y s) + C :=
    hn.mono (fun _ hs => he _ hs)
  rw [(ht.congr_of_eventuallyEq he').deriv,mul_assoc A,mul_assoc A]
  exact mul_le_mul_of_nonneg_left hd ha.le

theorem raw_terminal (hd : 2 ≤ d) [IsFiniteMeasure ν] (hne : ν ≠ 0)
    (hp : ∀ᵐ t ∂ν, 0 < t) :
    Terminal d (fun _ : Unit => fun g => ∫ t, density t g ∂ν) (fun _ => 1) := by
  obtain ⟨ha,hi⟩ := finite_admissible (show 2 ≤ d+2 by omega) hne hp
  refine (mix_terminal hd ha).affine
    (C := (∫ _t, (1:ℝ) ∂ν) - ∫ t, 1 - offset 1 t ∂ν) zero_lt_one ?_
  intro x hx
  obtain ⟨hv,he⟩ := centered (by omega) ha hi hx
  have hf : Integrable (fun t => density t x) ν := by
    simpa only [sub_add_cancel] using (hv.fun_add (integrable_const (1:ℝ)))
  rw [integral_sub hf (integrable_const _)] at he
  linarith

theorem potential_terminal (hd : 2 ≤ d) {β : ℝ} (hb : 0 < β) :
    Terminal d (fun _ : Unit => potential β) (fun _ => 1) := by
  have hp : 2 ≤ d+2 := by omega
  refine (mix_terminal hd (power_admissible hp hb)).affine
    (C := -((Gamma β)⁻¹ * ∫ t, 1 - offset 1 t ∂powerLaw β))
    (inv_pos.mpr (Gamma_pos_of_pos hb)) ?_
  exact fun _ hg => (potential_eq hp hb hg).trans (sub_eq_add_neg _ _)

end
end HeatKernel.FirstFoot.CommonRay
