/-
Differentiate the real part of the complex Weyl sum with the paper’s normalization.
-/
import PolarHeat.ExceptionalSet
import PolarHeat.ExponentialOrbits
import PolarHeat.DistinctWaves

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

variable [Finite (group R)]

def test (R : ι → Factor V) [Finite (group R)] (v q d : V) :=
  ∑ y ∈ orbitSet R v, sin (2*π*⟪y,q⟫) * ⟪y,d⟫

def realSum (R : ι → Factor V) [Finite (group R)] (v : V) :=
  ∑ y ∈ orbitSet R v, Harmonic.wave y

omit [Fintype ι] in
theorem real_part (v : V) : realSum R v = fun x => (orbitSum R v x).re := by
  ext x
  simp only [realSum,orbitSum,Finset.sum_apply,Complex.re_sum,Harmonic.wave,exponential,
    Complex.exp_ofReal_mul_I_re]

omit [Fintype ι] in
theorem test_derivative (v q d : V) :
    fderiv ℝ (realSum R v) q d = -(2*π)*test R v q d := by
  have h (y : V) : HasFDerivAt (Harmonic.wave y)
      (-sin (2*π*⟪y,q⟫) • ((2*π) • innerSL ℝ y)) q :=
    ((innerSL ℝ y).hasFDerivAt.const_mul (2*π)).cos
  have he := HasFDerivAt.sum (u := orbitSet R v) (fun y _ => h y)
  rw [realSum,he.fderiv,_root_.sum_apply,test,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [_root_.smul_apply,smul_eq_mul,innerSL_apply_apply]
  ring

end
end PolarHeat.Exceptional
