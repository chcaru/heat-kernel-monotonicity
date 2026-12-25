/-
Two consecutive Taylor coefficients after a zero of any prescribed order.
-/
import FirstFoot.RadialTurns
import Mathlib.Analysis.Calculus.LHopital

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d : ℕ} {f g : ℝ → ℝ} {a b : ℝ}

def Expansion (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  Tendsto (fun h => (f h - (a/d.factorial)*h^d)/h^(d+1))
    (𝓝[≠] (0:ℝ)) (𝓝 (b/(d+1).factorial))

theorem order_zero (hd : HasDerivAt f b 0) : Expansion 0 f (f 0) b := by
  simp only [Expansion,zero_add,pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,mul_one,div_one]
  exact hd.tendsto_slope.congr fun h => by rw [slope_def_field,sub_zero]

theorem raise (hd : ∀ h, HasDerivAt f (g h) h) (hz : f 0 = 0) (he : Expansion d g a b) :
    Expansion (d+1) f a b := by
  have hf (x : ℝ) :
      HasDerivAt (fun h => f h - (a/(d+1).factorial)*h^(d+1))
        (g x - (a/d.factorial)*x^d) x := by
    refine ((hd x).fun_sub (((hasDerivAt_id' x).pow (d+1)).const_mul
      (a/(d+1).factorial))).congr_deriv ?_
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
    have hn : (↑(d+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
  have hp (x : ℝ) :
      HasDerivAt (fun h : ℝ => h^(d+1+1)) ((↑(d+1+1:ℕ):ℝ)*x^(d+1)) x := by
    simpa only [Nat.add_sub_cancel,mul_one] using! (hasDerivAt_id' x).pow (d+1+1)
  have hh := he.div_const (↑(d+1+1:ℕ):ℝ)
  rw [div_div,mul_comm (↑(d+1).factorial:ℝ),← Nat.cast_mul,← Nat.factorial_succ] at hh
  refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hf) (Eventually.of_forall hp)
    ?_ ?_ ?_ (hh.congr fun x => ?_)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by positivity) (pow_ne_zero _ (show x ≠ 0 from hx))
  · have hc := (hf 0).continuousAt.tendsto
    rw [hz,zero_pow (by omega : d+1 ≠ 0),mul_zero,sub_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · have hc := (hp 0).continuousAt.tendsto
    rw [zero_pow (by omega : d+1+1 ≠ 0)] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  rw [div_div,mul_comm (x^(d+1))]

end Radial

end
end HeatKernel.FirstFoot
