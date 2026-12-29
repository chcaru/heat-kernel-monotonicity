/-
Both diagonal sign changes preserve each orbit of roots.
-/
import PolarHeat.FourActions

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE.Four
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v w z x A B C D : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {m : Mirror V} {T : V ≃ₗᵢ[ℝ] V} {g : V → ℝ}

set_option maxHeartbeats 1200000 in
lemma short_first (hg : Function.Even g)
    (h₁ : T A = -A) (h₂ : T B = B) (h₃ : T C = C) (h₄ : T D = D) :
    short A B C D (g ∘ T) = short A B C D g := by
  simp only [short,pair,Function.comp_apply]
  rw [
    show T (A-B) = -(A+B) by simp only [map_sub,h₁,h₂]; module,
    show T (A+B) = -(A-B) by simp only [map_add,h₁,h₂]; module,
    show T (A-C) = -(A+C) by simp only [map_sub,h₁,h₃]; module,
    show T (A+C) = -(A-C) by simp only [map_add,h₁,h₃]; module,
    show T (A-D) = -(A+D) by simp only [map_sub,h₁,h₄]; module,
    show T (A+D) = -(A-D) by simp only [map_add,h₁,h₄]; module,
    show T (B-C) = B-C by simp only [map_sub,h₂,h₃],
    show T (B+C) = B+C by simp only [map_add,h₂,h₃],
    show T (B-D) = B-D by simp only [map_sub,h₂,h₄],
    show T (B+D) = B+D by simp only [map_add,h₂,h₄],
    show T (C-D) = C-D by simp only [map_sub,h₃,h₄],
    show T (C+D) = C+D by simp only [map_add,h₃,h₄]]
  simp only [hg _]
  ring

set_option maxHeartbeats 1200000 in
lemma long_first (hg : Function.Even g)
    (h₁ : T A = -A) (h₂ : T B = B) (h₃ : T C = C) (h₄ : T D = D) :
    long A B C D (g ∘ T) = long A B C D g := by
  simp only [long,pair,Function.comp_apply]
  rw [
    show T ((2:ℝ) • A) = -((2:ℝ) • A) by simp only [map_smul,h₁]; module,
    show T ((2:ℝ) • B) = (2:ℝ) • B by simp only [map_smul,h₂],
    show T ((2:ℝ) • C) = (2:ℝ) • C by simp only [map_smul,h₃],
    show T ((2:ℝ) • D) = (2:ℝ) • D by simp only [map_smul,h₄],
    show T (A-(B+C+D)) = -(A+(B+C+D)) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A+(B+C+D)) = -(A-(B+C+D)) by simp only [map_add,h₁,h₂,h₃,h₄]; module,
    show T (A-(C+D-B)) = -(A+(C+D-B)) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A+(C+D-B)) = -(A-(C+D-B)) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A-(B+D-C)) = -(A+(B+D-C)) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A+(B+D-C)) = -(A-(B+D-C)) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A-(B+C-D)) = -(A+(B+C-D)) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A+(B+C-D)) = -(A-(B+C-D)) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module]
  simp only [hg _]
  ring

set_option maxHeartbeats 1200000 in
lemma short_last (_hg : Function.Even g)
    (h₁ : T A = A) (h₂ : T B = B) (h₃ : T C = C) (h₄ : T D = -D) :
    short A B C D (g ∘ T) = short A B C D g := by
  simp only [short,pair,Function.comp_apply]
  rw [
    show T (A-B) = A-B by simp only [map_sub,h₁,h₂],
    show T (A+B) = A+B by simp only [map_add,h₁,h₂],
    show T (A-C) = A-C by simp only [map_sub,h₁,h₃],
    show T (A+C) = A+C by simp only [map_add,h₁,h₃],
    show T (A-D) = A+D by simp only [map_sub,h₁,h₄]; module,
    show T (A+D) = A-D by simp only [map_add,h₁,h₄]; module,
    show T (B-C) = B-C by simp only [map_sub,h₂,h₃],
    show T (B+C) = B+C by simp only [map_add,h₂,h₃],
    show T (B-D) = B+D by simp only [map_sub,h₂,h₄]; module,
    show T (B+D) = B-D by simp only [map_add,h₂,h₄]; module,
    show T (C-D) = C+D by simp only [map_sub,h₃,h₄]; module,
    show T (C+D) = C-D by simp only [map_add,h₃,h₄]; module]
  ring

set_option maxHeartbeats 1200000 in
lemma long_last (hg : Function.Even g)
    (h₁ : T A = A) (h₂ : T B = B) (h₃ : T C = C) (h₄ : T D = -D) :
    long A B C D (g ∘ T) = long A B C D g := by
  simp only [long,pair,Function.comp_apply]
  rw [
    show T ((2:ℝ) • A) = (2:ℝ) • A by simp only [map_smul,h₁],
    show T ((2:ℝ) • B) = (2:ℝ) • B by simp only [map_smul,h₂],
    show T ((2:ℝ) • C) = (2:ℝ) • C by simp only [map_smul,h₃],
    show T ((2:ℝ) • D) = -((2:ℝ) • D) by simp only [map_smul,h₄]; module,
    show T (A-(B+C+D)) = A-(B+C-D) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A+(B+C+D)) = A+(B+C-D) by simp only [map_add,h₁,h₂,h₃,h₄]; module,
    show T (A-(C+D-B)) = A+(B+D-C) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A+(C+D-B)) = A-(B+D-C) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A-(B+D-C)) = A+(C+D-B) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A+(B+D-C)) = A-(C+D-B) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A-(B+C-D)) = A-(B+C+D) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module,
    show T (A+(B+C-D)) = A+(B+C+D) by simp only [map_add,map_sub,h₁,h₂,h₃,h₄]; module]
  simp only [hg _]
  ring
end
end PolarHeat.PDE.Four
