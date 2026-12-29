/-
Distance to one lift of the pole, measured on a product cover.
Quadratic expansion is exact along directions on which the active
linear terms agree. No differentiability of the cut locus is used.
-/
import PolarHeat.CoupledWitness
import PolarHeat.Quotient
import Mathlib.Analysis.Calculus.Deriv.Pow

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H : Submodule ℤ V} {z w ξ : V}

variable {Q : Submodule ℤ V} {x v : V}

def cost (Q : Submodule ℤ V) (w x : V) : ℝ := ‖proj Q (x-w)‖ ^ 2 / 2

omit [InnerProductSpace ℝ V] in
lemma cost_translate (Q : Submodule ℤ V) (w x : V) {y : V} (hy : y ∈ Q) :
    cost Q (w+y) x = cost Q w x := by
  have he : proj Q (x - (w+y)) = proj Q (x-w) := by
    rw [proj_eq, ← sub_sub, sub_sub_cancel]
    exact hy
  rw [cost, cost, he]

lemma cost_lower [FiniteDimensional ℝ V] [DiscreteTopology Q] (hq : Q ≤ L) (hw : w ∈ L)
    (hx : InCell L x) : ‖x‖ ^ 2 / 2 ≤ cost Q w x := by
  obtain ⟨a,ha⟩ := exists_nearest Q (x-w)
  rw [← cost_translate _ _ _ ha.1, cost, ← sub_sub, cell_dist.mp ha.translate]
  have he := hx.2 _ (L.add_mem hw (hq ha.1))
  rw [sub_zero, ← sub_sub] at he
  gcongr

omit [InnerProductSpace ℝ V] in
lemma sheet_near {a : V} (hq : Q ≤ L) (hw : w ∈ L) (hx : InCell L x)
    (he : cost Q w x = ‖x‖ ^ 2 / 2) (ha : Nearest Q (x-w) a) :
    Nearest L x (w+a) := by
  rw [← cost_translate _ _ _ ha.1, cost, ← sub_sub, cell_dist.mp ha.translate] at he
  have he' : ‖x - (w+a)‖ = ‖x-0‖ := by
    rw [sub_zero, ← sub_sub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    linarith
  exact ⟨L.add_mem hw (hq ha.1), fun _ hy => he'.trans_le (hx.2 _ hy)⟩

omit [InnerProductSpace ℝ V] in
lemma cost_zero (hq : Q ≤ L) (hx : InCell L x) : cost Q 0 x = ‖x‖ ^ 2 / 2 := by
  have hm : InCell Q x := ⟨Q.zero_mem, fun _ h => hx.2 _ (hq h)⟩
  rw [cost, sub_zero, cell_dist.mp hm]

lemma cost_derivative [FiniteDimensional ℝ V] [DiscreteTopology Q] {b : ℝ}
    (hs : ∀ a, Nearest Q (x-w) a → ⟪x-(w+a),v⟫ = b) :
    HasDerivAt (fun t : ℝ => cost Q w (x + t • v)) b 0 := by
  have he : Tendsto (fun t : ℝ => x + t • v - w) (𝓝 0) (𝓝 (x-w)) := by
    simpa using! (show Continuous (fun t : ℝ => x + t • v - w) by fun_prop).tendsto 0
  have hsq : HasDerivAt (fun t : ℝ => cost Q w x + t*b + t^2 * (‖v‖^2/2)) b 0 := by
    simpa using! ((((hasDerivAt_id' (0:ℝ)).mul_const b).const_add (cost Q w x)).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (‖v‖^2/2)))
  refine hsq.congr_of_eventuallyEq ?_
  filter_upwards [he.eventually (Nearest.local Q (x-w))] with t ht
  obtain ⟨a,ha⟩ := exists_nearest Q (x + t • v - w)
  have hy := ht a ha
  rw [← cost_translate _ _ _ ha.1, ← cost_translate Q w x ha.1, cost, cost,
    ← sub_sub, ← sub_sub, cell_dist.mp ha.translate, cell_dist.mp hy.translate]
  have he' := hs _ hy
  rw [← sub_sub] at he'
  rw [add_sub_right_comm, add_sub_right_comm, norm_add_sq_real, real_inner_smul_right,
    he', norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring
end
end PolarHeat
