/-
A continuous expression for the first transport derivative along the edge. It makes sense even where other derivatives of the primitive have singular expressions.
-/
import PolarHeat.PrimitiveSlope
import PolarHeat.GrassmannianSign

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff


def edgeSlope (r : ℝ) (f : Fin 3 → V) (x : V) :=
  along (entry r f x 0) (entry r f x 1) (entry r f x 2)/r

lemma entry_continuous (r : ℝ) (f : Fin 3 → V) (i) :
    Continuous (fun x => entry r f x i) := by unfold entry;fun_prop

lemma Inside.near (h : Inside r f x) : ∀ᶠ y in 𝓝 x, Inside r f y :=
  Interior.near h ((entry_continuous _ _ 0).tendsto _)
    ((entry_continuous _ _ 1).tendsto _) ((entry_continuous _ _ 2).tendsto _)

variable (h : Data (n := 2) r 2 0 1 f R L)
include h

omit h in
lemma entry_line (r : ℝ) (f : Fin 3 → V) (x : V) (v : V) (t : ℝ) (i) :
    entry r f (x+t • v) i = entry r f x i + t * entry r f v i := by
  simp only [entry,inner_add_right,real_inner_smul_right]

lemma Data.edge_line (x : V) (t : ℝ) :
    entry r f (x+t • direction f 1 2) 0 = entry r f x 0 - t ∧
    entry r f (x+t • direction f 1 2) 1 = entry r f x 1 + t ∧
    entry r f (x+t • direction f 1 2) 2 = entry r f x 2 + t := by
  simp only [entry_line]
  norm_num [entry,direction,inner_add_right,inner_neg_right,h.dual,
    show (0:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,
    show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 1 by decide,sub_eq_add_neg]

lemma Data.along_inside [FiniteDimensional ℝ V] (hs : Simple R) {A : V → ℝ}
    (ha : TransportInput R A) (hx : Inside r f x) :
    D (direction f 1 2) A x = edgeSlope r f x := by
  have hg := h.generic hs hx
  apply (fixed_line ((ha.smooth x (fun i => (hg i).2)).differentiableAt one_ne_zero)
    (direction f 1 2)).unique
  apply ((primitive_along hx).div_const r).congr_of_eventuallyEq
  have he : Tendsto (fun t : ℝ => x+t • direction f 1 2) (𝓝 0) (𝓝 x) := by
    simpa using! ((show Continuous (fun t : ℝ => x+t • direction f 1 2) by fun_prop).tendsto 0)
  filter_upwards [he.eventually hx.near] with t ht
  obtain ⟨h₁,h₂,h₃⟩ := h.edge_line x t
  rw [h.interior_formula hs ha ht,h₁,h₂,h₃]
end
end PolarHeat.ClassicalType
