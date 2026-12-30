/-
Some fixed radial direction has a nonzero Gaussian limit on the weight triangle.
-/
import PolarHeat.TripleProjection
import PolarHeat.CyclicTriangleAmplitude

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

variable [FiniteDimensional ℝ V] [DiscreteTopology (weights e)] [DecidableEq V]

theorem Data.triangle_obstruction (d : Data r m e R (weights e)) (hij : i ≠ j) :
    let q := triangle e i j
    let S : Finset V := {0,e i,e i+e j}
    ∃ u ∈ S, (∑ c ∈ S, -⟪q-c,q-u⟫ * amp R (q-c)) ≠ 0 := by
  intro q S
  have ht := d.weight_triple hij
  let a := 1/(n:ℝ)
  let b := (1-a)/2
  have he : q = a • e i + b • (e i + e j) := by unfold q triangle b a;module
  by_contra! ha
  have hx := (ht.projection he R).mp ha
  change amp R q = (1-a-b)*(∑ c ∈ S, amp R (q-c)) ∧
    amp R (q-e i) = a*(∑ c ∈ S, amp R (q-c)) ∧ _ at hx
  have hu := d.weight_ratio hij
  have hv : 1 < amp R (q-e i) / amp R q := hu.1.symm ▸ hu.2.2.1
  rw [lt_div_iff₀ (show 0 < amp R q from exp_pos _),one_mul,hx.1,hx.2.1] at hv
  have hr : a ≤ 1/4 := d.reciprocals.2
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (by unfold b;linarith : a ≤ 1-a-b)
    (sum_nonneg fun _ _ => (exp_pos _).le))) hv

end
end PolarHeat.TypeA
