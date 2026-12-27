/-
The acceleration term of a Peano expansion and its product rule.
-/
import FootCurvature.Three

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

open Radial

variable {d : ℕ} {a b c e z w y : ℝ} {f g : ℝ → ℝ}

def Quadratic (f : ℝ → ℝ) (b c : ℝ) :=
  Tendsto (fun h => (f h - f 0 - b*h)/h^2) (𝓝[≠] (0:ℝ)) (𝓝 (c/2))

theorem Quadratic.of_deriv (hd : ∀ h, HasDerivAt f (g h) h) (hg : HasDerivAt g c 0) :
    Quadratic f (g 0) c := by
  have hf := Three.zero hd hg
  norm_num [Three,Expansion,Nat.factorial] at hf
  exact hf

theorem Quadratic.first (hf : Quadratic f b c) : HasDerivAt f b 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have h := (Tendsto.mul hf (tendsto_id.mono_left
    (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ)))).add_const b
  rw [mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x ≠ 0 := hx
  rw [slope_def_field,sub_zero,id_eq]
  field_simp
  ring

theorem Quadratic.mul (hf : Quadratic f b c) (hg : Quadratic g z w) :
    Quadratic (fun h => f h * g h) (b*g 0 + f 0*z)
      (c*g 0 + 2*b*z + f 0*w) := by
  have h0 := hg.first.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have h := (((Tendsto.mul hf h0).add (hg.first.tendsto_slope.const_mul b))).add
    (Tendsto.const_mul (f 0) hg)
  rw [show c/2*g 0 + b*z + f 0*(w/2) = (c*g 0+2*b*z+f 0*w)/2 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x ≠ 0 := hx
  rw [slope_def_field,sub_zero]
  field_simp
  ring

theorem Quadratic.constant (a : ℝ) : Quadratic (fun _ => a) 0 0 := by
  simp [Quadratic]

theorem Quadratic.pow (hf : Quadratic f b c) (d : ℕ) :
    ∃ u v, Quadratic (fun h => f h ^ d) u v := by
  induction d with
  | zero => exact ⟨0,0,by simpa using Quadratic.constant 1⟩
  | succ d ih =>
    obtain ⟨u,v,hh⟩ := ih
    simp only [pow_succ]
    exact ⟨_,_,hh.mul hf⟩

theorem Quadratic.scale (hf : Quadratic f b c) (z : ℝ) :
    Quadratic (fun h => z*f h) (z*b) (z*c) := by
  simpa only [zero_mul,zero_add,mul_zero] using (Quadratic.constant z).mul hf

end
end HeatKernel.FirstFoot.FootCurvature
