/-
Recover the axial and adjacent exchange reflections, including the exchange across the exceptional wall.
-/
import PolarHeat.ReflectedDirections
import PolarHeat.FourOrderedCoordinates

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

open Four ClassicalType

def basic (D : Subgroup (V ≃ₗᵢ[ℝ] V)) (A B C Z : V) :=
  Has D A ∧ Has D Z ∧ Has D (B-C) ∧ Has D (C-Z) ∧ Has D (A-(B+C+Z))

theorem initial (A B C Z : V) : basic (reflections (axes A B C Z)) A B C Z := by
  refine ⟨has_neg.mp (from_panel (w := ⟨-A,-1⟩) (Or.inl rfl)),?_,?_,?_,?_⟩
  · apply (has_smul (by norm_num : (3:ℝ) ≠ 0)).mp
    rw [show (3:ℝ) • Z = B+C+Z-(B+C-(2:ℝ) • Z) by module]
    exact from_panel (w := ⟨_,0⟩) (Or.inr (Or.inr ⟨1,rfl⟩))
  · exact from_panel (w := ⟨_,0⟩) (Or.inr (Or.inl rfl))
  · apply (has_smul two_ne_zero).mp
    rw [show (2:ℝ) • (C-Z) = B+C-(2:ℝ) • Z-(B-C) by module]
    exact from_panel (w := ⟨_,0⟩) (Or.inr (Or.inr ⟨2,rfl⟩))
  · exact from_panel (w := ⟨_,0⟩) (Or.inr (Or.inr ⟨0,rfl⟩))

lemma crosses (h : Quad r A B C Z) :
    reflect (A-(B+C+Z)) (C+Z) = A-B := by
  have hr := h.pos
  have hn : ‖A-(B+C+Z)‖^2 = 4*r := by
    simp only [norm_sub_sq_real,norm_add_sq_real,inner_add_left,inner_add_right,
      h.hu,h.hv,h.hw,h.hz,h.uv,h.uw,h.uz,h.vw,h.vz,h.wz]
    ring
  have he : ⟪A-(B+C+Z),C+Z⟫ = -2*r := by
    simp [inner_sub_left,inner_add_left,inner_add_right,real_inner_comm C Z,
      h.hw,h.hz,h.uw,h.uz,h.vw,h.vz,h.wz]
    ring
  change (Mirror.mk (A-(B+C+Z)) 0).linear _ = _
  rw [Mirror.linear_eq]
  dsimp only
  rw [he,hn,show 2*(-2*r)/(4*r) = -1 by field_simp;ring]
  module
end
end PolarHeat.Enlarged
