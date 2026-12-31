/-
Membership of reflections is invariant under change of scale and transport by a group element.
-/
import PolarHeat.ExactFold
import PolarHeat.WeylConjugacy

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Harmonic
variable {ι : Type} [Fintype ι] {R : ι → Factor V} {n : ι → ℕ}
    {m : ℕ} {b : Fin (m+1) → V} {F : Set (Mirror V)} {T U : V ≃ₗᵢ[ℝ] V}

variable {D : Subgroup (V ≃ₗᵢ[ℝ] V)} {w : Mirror V} {A B C Z : V}

def Has (D : Subgroup (V ≃ₗᵢ[ℝ] V)) (x : V) := reflect x ∈ D

lemma has_smul (hr : r ≠ 0) : Has D (r • x) ↔ Has D x := by
  unfold Has reflect Mirror.linear
  simp only [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hr)]

lemma has_neg : Has D (-x) ↔ Has D x := by
  rw [← neg_one_smul ℝ x]
  exact has_smul (by norm_num)

lemma has_test (D : Subgroup (V ≃ₗᵢ[ℝ] V)) : RootTest (Has D) := by
  refine ⟨?_,fun _ => has_neg⟩
  have h : reflect (0:V) = 1 := by
    ext x
    rw [reflect_eq]
    simp
  rw [Has,h]
  exact D.one_mem

lemma Has.conjugate (h : Has D x) (ht : T ∈ D) : Has D (T x) := by
  have he := refl_conjugate T x
  rw [← eq_mul_inv_iff_mul_eq] at he
  rw [Has,he]
  exact D.mul_mem (D.mul_mem ht h) (D.inv_mem ht)

lemma from_panel (hw : w ∈ panels b) : Has (reflections b) w.n :=
  Subgroup.subset_closure ⟨w,hw,rfl⟩
end
end PolarHeat.Enlarged
