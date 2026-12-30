/-
Recovering the short and middle multiplicities from the weighted rows in the reciprocal frame.
-/
import PolarHeat.SignedEnergy
import PolarHeat.MiddleCount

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

lemma Chart.frame (h : Chart r f) : Equiaxial r⁻¹ 0 (rescale r ∘ f) := by
  refine ⟨inv_pos.mpr h.positive,fun i j => ?_⟩
  let a := rescale r (f i)
  change ⟪a,r⁻¹ • f j⟫ = _
  rw [real_inner_smul_right,sub_zero]
  exact congrArg (r⁻¹ * ·) (h.dual i j)

lemma from_rows {d : Fin (n+1) → V} (a : Rows R d s 0 m) (x : V) :
    Dynkin.mult R x = s*(∑ i,atom x (d i)) + m/2 * Signed.middle d (atom x) := by
  rw [Dynkin.mult,a _ (atom_even x),zero_mul,add_zero];rfl

lemma axis_value {d : Fin (n+1) → V} (a : Rows R d s 0 m) (b : Equiaxial r 0 d) (i) :
    Dynkin.mult R (d i) = s := by
  have hs (j) : atom (d i) (d j) = if i = j then 1 else 0 := by
    simpa using b.atom_axis one_ne_zero i j
  rw [from_rows a,b.other (by rw [b.norm_sq];linarith [b.pos])]
  simp [hs]

lemma middle_value {d : Fin (n+1) → V} (a : Rows R d s 0 m)
    (b : Equiaxial r 0 d) (he : i ≠ j) :
    Dynkin.mult R (d i + d j) = m := by
  have hp (k) : atom (d i + d j) (d k) = 0 :=
    Signed.separate (by rw [b.plus_sq he,b.norm_sq];linarith [b.pos])
  have hq (k) : atom (d i + d j) ((2:ℝ) • d k) = 0 :=
    Signed.separate (by rw [b.plus_sq he,b.double_sq];linarith [b.pos])
  have ht := b.pair_count he (.inr rfl)
  rw [Signed.count_eval] at ht
  simp only [hp,hq,sum_const_zero,zero_add] at ht
  rw [from_rows a]
  simp only [hp,sum_const_zero,mul_zero,zero_add]
  linear_combination m * ht

end
end PolarHeat.ClassicalType
