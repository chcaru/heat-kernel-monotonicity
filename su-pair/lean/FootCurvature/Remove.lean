/-
Recover the acceleration of the removable quotient from its
three coefficients. Factorials cancel against the normalization.
-/
import FootCurvature.Quadratic

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

open Radial

variable {d : ℕ} {a b c e z w y : ℝ} {f g : ℝ → ℝ}

theorem Three.remove (h : Three d f a b c) :
    Quadratic (Radial.remove d f a) (b/(d+1)) (2*c/((d+1)*(d+2))) := by
  have hh := Tendsto.const_mul (↑d.factorial:ℝ) h
  have hn : 0 < (↑d.factorial:ℝ) := by positivity
  have hb : (↑d.factorial:ℝ) * (c/(d+1+1).factorial) = 2*c/((d+1)*(d+2))/2 := by
    rw [Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul]
    push_cast
    field_simp
    ring
  rw [hb] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hne : x ≠ 0 := hx
  rw [Radial.remove,Radial.remove,if_neg hne,if_pos rfl,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ,pow_succ,pow_succ]
  field_simp
  ring

theorem Quadratic.unique_left (hf : Quadratic f b c) (hg : Quadratic g b e)
    (h0 : f 0 = g 0) (h : f =ᶠ[𝓝[<] 0] g) : c = e := by
  apply (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp
  apply tendsto_nhds_unique_of_eventuallyEq (hf.mono_left (nhdsLT_le_nhdsNE _))
    (hg.mono_left (nhdsLT_le_nhdsNE _))
  filter_upwards [h] with x hx
  rw [hx,h0]

theorem Quadratic.arg_mul (hf : Quadratic f b c) (z : ℝ) (hz : z ≠ 0) :
    Quadratic (fun h => f (z*h)) (z*b) (z^2*c) := by
  have hv : Tendsto (fun h => z*h) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_mul z).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero hz hx
  have hh := (Tendsto.comp hf hv).const_mul (z^2)
  rw [← mul_div_assoc] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x ≠ 0 := hx
  rw [Function.comp_apply,mul_zero]
  field_simp

end
end HeatKernel.FirstFoot.FootCurvature
