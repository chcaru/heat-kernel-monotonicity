/-
Read the opposite long root in the signed B frame.
-/
import PolarHeat.AxisReading

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open Dynkin

lemma difference_value {d : Fin (n+1) → V} (a : Rows R d s 0 m)
    (b : Equiaxial r 0 d) (he : i ≠ j) :
    Dynkin.mult R (d i - d j) = m := by
  have hv : ‖d i - d j‖^2 = 2*r := by
    rw [norm_sub_sq_real,b.norm_sq,b.norm_sq,b.ortho he];ring
  have hp (k) : atom (d i - d j) (d k) = 0 :=
    Signed.separate (by rw [hv,b.norm_sq];linarith [b.pos])
  have hq (k) : atom (d i - d j) ((2:ℝ) • d k) = 0 :=
    Signed.separate (by rw [hv,b.double_sq];linarith [b.pos])
  have ht := b.pair_count he (.inl rfl)
  rw [Signed.count_eval] at ht
  simp only [hp,hq,sum_const_zero,zero_add] at ht
  rw [from_rows a]
  simp only [hp,sum_const_zero,mul_zero,zero_add]
  linear_combination m * ht

end
end PolarHeat.ClassicalType
