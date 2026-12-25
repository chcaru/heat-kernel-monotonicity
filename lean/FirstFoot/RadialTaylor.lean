/-
Linear combinations of expansions and differentiation of the removable quotient.
-/
import FirstFoot.RadialDivision

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d : ℕ} {f g : ℝ → ℝ} {a b c e : ℝ}

theorem Expansion.add (hf : Expansion d f a b) (hg : Expansion d g c e) :
    Expansion d (fun h => f h + g h) (a+c) (b+e) := by
  unfold Expansion
  rw [add_div b e]
  exact (Tendsto.add hf hg).congr fun h => by ring

theorem Expansion.scale (hf : Expansion d f a b) (r : ℝ) :
    Expansion d (fun h => r*f h) (r*a) (r*b) := by
  unfold Expansion
  rw [mul_div_assoc r b]
  exact (hf.const_mul r).congr fun h => by ring

def remove (d : ℕ) (f : ℝ → ℝ) (a h : ℝ) : ℝ :=
  if h = 0 then a else d.factorial*f h/h^d

theorem Expansion.derivative (hf : Expansion d f a b) :
    HasDerivAt (remove d f a) (b/(d+1)) 0 := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hh := hf.const_mul (↑d.factorial:ℝ)
  have hn : (↑d.factorial:ℝ) ≠ 0 := by positivity
  have he : (↑d.factorial:ℝ)*(b/(d+1).factorial) = b/(d+1) := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [he] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with h h0
  have hne : h ≠ 0 := h0
  rw [slope_def_field,remove,remove,if_neg hne,if_pos rfl,sub_zero,pow_succ]
  field_simp

theorem sine_remove : remove 1 Real.sin 1 = Real.sinc := by
  funext h
  by_cases hh : h = 0
  · simp [hh,remove]
  simp [remove,hh,sinc_of_ne_zero hh]

theorem sinc_slope : HasDerivAt Real.sinc 0 0 := by
  have h0 := order_zero (Real.hasDerivAt_cos 0)
  rw [cos_zero,sin_zero,neg_zero] at h0
  have hd := (raise Real.hasDerivAt_sin sin_zero h0).derivative
  rwa [sine_remove,zero_div] at hd

end Radial

end
end HeatKernel.FirstFoot
