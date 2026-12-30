/-
Transport the nonzero Weyl moment to the derivative of the leading heat layer.
-/
import PolarHeat.ExceptionalTerms
import PolarHeat.CyclicTransfer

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

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}

omit [Fintype ι] [FiniteDimensional ℝ V] in
theorem sum_differentiable (v q : V) : DifferentiableAt ℝ (realSum R v) q := by
  have h (y : V) : HasFDerivAt (Harmonic.wave y)
      (-sin (2*π*⟪y,q⟫) • ((2*π) • innerSL ℝ y)) q :=
    ((innerSL ℝ y).hasFDerivAt.const_mul (2*π)).cos
  exact (HasFDerivAt.sum (u := orbitSet R v) (fun y _ => h y)).differentiableAt

omit [Fintype ι] in
theorem heat_slope (u : TypeA.Leading D m (realSum R x)) (q d : V) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ (D.layer (rate m)) q d = -(2*π)*test R x q d*c := by
  obtain ⟨b,hb,hd⟩ := u.derivative (fixed_line (sum_differentiable x q) d)
  rw [test_derivative,mul_comm] at hd
  exact ⟨b,hb,hd⟩

omit [Fintype ι] in
theorem heat_positive (u : TypeA.Leading D m (realSum R x)) (hc : test R x q q < 0) :
    ∀ᶠ t in atTop, 0 < fderiv ℝ (D.profile t) q q := by
  obtain ⟨b,hb,hd⟩ := heat_slope u q q
  have he := D.slope_limit u.2.1 q q
  rw [hd] at he
  have hp := mul_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity : 0 < 2*π)) hc) hb
  exact (he.eventually (lt_mem_nhds hp)).mono fun t ht => pos_of_mul_pos_right ht (exp_pos _).le

end
end PolarHeat.Exceptional
