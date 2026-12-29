/-
A real telescoping identity for the cotangent term of a reflected pair.
-/
import PolarHeat.CosineTrace

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


lemma cot_step (x b : ℝ) (hb : Real.sin b ≠ 0) :
    cot b * (Real.sin x - Real.sin (x-2*b)) = Real.cos x + Real.cos (x-2*b) := by
  rw [cot_eq_cos_div_sin,Real.sin_sub,Real.cos_sub,Real.sin_two_mul,Real.cos_two_mul']
  field_simp
  nlinarith only [congrArg (fun z => Real.cos b * Real.sin x * z) (sin_sq_add_cos_sq b),
    congrArg (fun z => Real.sin b * Real.cos x * z) (sin_sq_add_cos_sq b)]

lemma cot_sum (x b : ℝ) (hb : Real.sin b ≠ 0) (n : ℕ) :
    cot b * (Real.sin x - Real.sin (x-2*((n:ℝ)+1)*b)) =
      Real.cos x + Real.cos (x-2*((n:ℝ)+1)*b) +
      2 * ∑ k ∈ range n, Real.cos (x-2*((k:ℝ)+1)*b) := by
  induction n with
  | zero => simpa using cot_step x b hb
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,show x-2*(n+1+1:ℝ)*b = x-2*(n+1:ℝ)*b-2*b by ring]
    linarith [cot_step (x-2*(n+1:ℝ)*b) b hb]
end
end PolarHeat.Harmonic
