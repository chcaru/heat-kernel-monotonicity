/-
In orthogonal coordinates the familiar mixed-sign condition
implies the cone criterion. The coordinates need not be normalized.
-/
import PolarHeat.Comparison
import PolarHeat.Facets

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {κ : Type} [Fintype κ] {f : κ → V}

def Mixed (f : κ → V) (R : ι → Factor V) (x : V) : Prop :=
  ∀ i j, i ≠ j → ∑ a, (R a).weight x * ⟪(R a).a,f i⟫ * ⟪(R a).a,f j⟫ ≤ 0

omit [Fintype κ] in
lemma orthant_cone (f : κ → V) : Cone (orthant f) := by
  refine ⟨orthant_closed _, ?_, fun _ h => orthant_scale h⟩
  intro x hx y hy
  refine ⟨(space f).add_mem hx.1 hy.1, fun i => ?_⟩
  rw [inner_add_right]
  exact add_nonneg (hx.2 _) (hy.2 _)

omit [FiniteDimensional ℝ V] in
lemma matrix_symm (R : ι → Factor V) (x p q : V) :
    ⟪matrix R x p,q⟫ = ∑ i, (R i).weight x * ⟪(R i).a,p⟫ * ⟪(R i).a,q⟫ := by
  simp only [matrix, sum_inner, real_inner_smul_left]

omit [FiniteDimensional ℝ V] in
lemma matrix_flip (R : ι → Factor V) (x p q : V) :
    ⟪q,matrix R x p⟫ = ⟪matrix R x q,p⟫ := by
  rw [real_inner_comm, matrix_symm, matrix_symm]
  exact sum_congr rfl fun _ _ => by ring

omit [FiniteDimensional ℝ V] in
lemma Mixed.bound (h : Mixed f R x) (hf : Frame f) (hp : p ∈ orthant f) (i : κ) :
    ⟪f i,matrix R x p⟫ ≤ (⟪f i,matrix R x (f i)⟫ / ‖f i‖ ^ 2) * ⟪f i,p⟫ := by
  classical
  rw [matrix_flip, real_inner_comm p, hf.form hp.1]
  calc
    _ ≤ (⟪f i,p⟫ / ‖f i‖ ^ 2) * ⟪f i,matrix R x (f i)⟫ := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      apply add_le_of_nonpos_right
      refine sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (hp.2 j) (hf.pos j).le) ?_
      rw [real_inner_comm, matrix_symm]
      exact h i j (mem_erase.mp hj).1.symm
    _ = _ := by ring

omit [FiniteDimensional ℝ V] in
lemma Mixed.compatible (h : Mixed f R x) (hf : Frame f) (hs : space f = ⊤) :
    Compatible (orthant f) R x := by
  intro p hp
  obtain ⟨C,hC⟩ := (Set.finite_range
    (fun i => ⟪f i,matrix R x (f i)⟫ / ‖f i‖ ^ 2)).bddAbove
  refine ⟨C,by rw [hs]; trivial, fun i => ?_⟩
  rw [inner_sub_right, real_inner_smul_right]
  exact sub_nonneg.mpr ((h.bound hf hp i).trans
    (mul_le_mul_of_nonneg_right (hC (Set.mem_range_self i)) (hp.2 i)))
end
end PolarHeat.PDE
