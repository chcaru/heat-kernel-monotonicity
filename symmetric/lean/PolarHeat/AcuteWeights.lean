/-
An acute triangle has strictly interior circumcenter, at every scale.
-/
import PolarHeat.AcutePlane
import Mathlib.Tactic.LinearCombination

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

lemma acute_formula {u l c a b : ℝ} (hc : 0 < c) (hu : c < u) (hl : c < l)
    (hv : 2*(a*u + b*c) = u) (hw : 2*(a*c + b*l) = l) :
    a = l*(u-c)/(2*(u*l-c^2)) ∧ b = u*(l-c)/(2*(u*l-c^2)) ∧
    0 < a ∧ 0 < b ∧ a+b < 1 := by
  have up := hc.trans hu
  have lp := hc.trans hl
  have hd : 0 < 2*(u*l-c^2) := by
    rw [sq];exact mul_pos two_pos (sub_pos.mpr (mul_lt_mul hu hl.le hc up.le))
  have ha : a * (2*(u*l-c^2)) = l*(u-c) := by linear_combination l*hv - c*hw
  have hb : b * (2*(u*l-c^2)) = u*(l-c) := by linear_combination u*hw - c*hv
  refine ⟨(eq_div_iff hd.ne').mpr ha,(eq_div_iff hd.ne').mpr hb,
    pos_of_mul_pos_left (ha.symm ▸ mul_pos lp (sub_pos.mpr hu)) hd.le,
    pos_of_mul_pos_left (hb.symm ▸ mul_pos up (sub_pos.mpr hl)) hd.le,?_⟩
  apply lt_of_mul_lt_mul_right _ hd.le
  rw [add_mul,ha,hb]
  nlinarith [mul_pos hc (sub_pos.mpr hu),mul_pos hc (sub_pos.mpr hl)]
end
end PolarHeat
