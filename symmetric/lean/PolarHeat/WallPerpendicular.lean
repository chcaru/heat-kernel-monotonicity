/-
Reflections in the through walls fix the weighted sum of the opposite wall normals.
-/
import PolarHeat.WallVector

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

omit [FiniteDimensional ℝ V] in
theorem vector_fixed {A : V ≃ₗᵢ[ℝ] V} (hp : A q = q) (ha : Permutes R A) :
    A (wallVector R q) = wallVector R q := by
  obtain ⟨e,he⟩ := ha
  simp only [wallVector,walls,sum_filter,_root_.map_sum]
  symm
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i _
  have hi := A.inner_map_map (R i).a q
  rw [hp] at hi
  rw [← (he i).1,← hi]
  rcases (he i).2 with hh|hh <;> simp [hh,apply_ite A]

theorem vector_perp (h : StarFlow R G) {i : ι} (hi : i ∈ thru R q) :
    ⟪(R i).a,wallVector R q⟫ = 0 := by
  have he : bounce (R i).a (wallVector R q) = wallVector R q :=
    vector_fixed (bounce_fixed (mem_thru.mp hi)) (h.central.permutes (h.weyl i))
  have hh := (bounce (R i).a).inner_map_map (R i).a (wallVector R q)
  rw [he,bounce_self,inner_neg_left] at hh
  linarith

theorem vector_invariant (h : StarFlow R G) (q z : V) (s : ℝ) :
    D0 R q (z+s • wallVector R q) = D0 R q z := by
  rw [add_comm]
  apply weight_add
  intro i hi
  rw [real_inner_smul_right,vector_perp h hi,mul_zero]
end
end PolarHeat.Stratum
