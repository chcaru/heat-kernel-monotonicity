/-
The half-integral reflection on each root orbit, by explicit linear identities.
-/
import PolarHeat.FourWalls

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE.Four
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v w z x A B C D : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {m : Mirror V} {T : V ≃ₗᵢ[ℝ] V} {g : V → ℝ}

set_option maxHeartbeats 1200000 in
lemma short_half (_hg : Function.Even g)
    (h₁ : T A = (1/2:ℝ) • (A+B+C+D)) (h₂ : T B = (1/2:ℝ) • (A+B-C-D)) (h₃ : T C = (1/2:ℝ) • (A-B+C-D)) (h₄ : T D = (1/2:ℝ) • (A-B-C+D)) :
    short A B C D (g ∘ T) = short A B C D g := by
  simp only [short,pair,Function.comp_apply]
  rw [
    show T (A-B) = C+D by simp only [map_sub,h₁,h₂]; module,
    show T (A+B) = A+B by simp only [map_add,h₁,h₂]; module,
    show T (A-C) = B+D by simp only [map_sub,h₁,h₃]; module,
    show T (A+C) = A+C by simp only [map_add,h₁,h₃]; module,
    show T (A-D) = B+C by simp only [map_sub,h₁,h₄]; module,
    show T (A+D) = A+D by simp only [map_add,h₁,h₄]; module,
    show T (B-C) = B-C by simp only [map_sub,h₂,h₃]; module,
    show T (B+C) = A-D by simp only [map_add,h₂,h₃]; module,
    show T (B-D) = B-D by simp only [map_sub,h₂,h₄]; module,
    show T (B+D) = A-C by simp only [map_add,h₂,h₄]; module,
    show T (C-D) = C-D by simp only [map_sub,h₃,h₄]; module,
    show T (C+D) = A-B by simp only [map_add,h₃,h₄]; module]
  ring

set_option maxHeartbeats 1200000 in
lemma long_half (hg : Function.Even g)
    (h₁ : T A = (1/2:ℝ) • (A+B+C+D)) (h₂ : T B = (1/2:ℝ) • (A+B-C-D)) (h₃ : T C = (1/2:ℝ) • (A-B+C-D)) (h₄ : T D = (1/2:ℝ) • (A-B-C+D)) :
    long A B C D (g ∘ T) = long A B C D g := by
  simp only [long,pair,Function.comp_apply]
  rw [
    show T ((2:ℝ) • A) = A+(B+C+D) by simp only [map_smul,h₁]; module,
    show T ((2:ℝ) • B) = A-(C+D-B) by simp only [map_smul,h₂]; module,
    show T ((2:ℝ) • C) = A-(B+D-C) by simp only [map_smul,h₃]; module,
    show T ((2:ℝ) • D) = A-(B+C-D) by simp only [map_smul,h₄]; module,
    show T (A-(B+C+D)) = -(A-(B+C+D)) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A+(B+C+D)) = (2:ℝ) • A by simp only [map_add,h₁,h₂,h₃,h₄]; module,
    show T (A-(C+D-B)) = (2:ℝ) • B by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A+(C+D-B)) = A+(C+D-B) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A-(B+D-C)) = (2:ℝ) • C by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A+(B+D-C)) = A+(B+D-C) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A-(B+C-D)) = (2:ℝ) • D by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A+(B+C-D)) = A+(B+C-D) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module]
  simp only [hg _]
  ring
end
end PolarHeat.PDE.Four
