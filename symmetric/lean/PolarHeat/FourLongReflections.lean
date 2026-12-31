/-
Each long-root reflection is a conjugate of an axial reflection or of the exceptional reflection.
-/
import PolarHeat.FourShortReflections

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

lemma Has.signed (hu : Has D (A-B)) (ha : Has D A) (ho : ⟪A,B⟫ = 0) :
    pair (RootTest.miss (Has D)) A B = 0 := by
  have h := hu.reversed.plus ha ((real_inner_comm _ _).trans ho)
  rw [add_comm] at h
  exact (RootTest.pairs ..).mpr ⟨hu,h⟩

theorem basic.long (p : basic D A B C Z) (h : Quad r A B C Z) :
    Four.long A B C Z (RootTest.miss (Has D)) = 0 := by
  obtain ⟨a,b,c,z⟩ := p.signs h
  have h₀ := p.2.2.2.2
  have h₁ : Has D (A-(C+Z-B)) := by
    apply h₀.apply b
    rw [map_sub,map_add,map_add,flips,fixes ((real_inner_comm _ _).trans h.uv),
      fixes h.vw,fixes h.vz]
    abel
  have h₂ : Has D (A-(B+Z-C)) := by
    apply h₀.apply c
    rw [map_sub,map_add,map_add,flips,fixes ((real_inner_comm _ _).trans h.uw),
      fixes ((real_inner_comm _ _).trans h.vw),fixes h.wz]
    abel
  have h₃ : Has D (A-(B+C-Z)) := by
    apply h₀.apply z
    rw [map_sub,map_add,map_add,flips,fixes ((real_inner_comm _ _).trans h.uz),
      fixes ((real_inner_comm _ _).trans h.vz),fixes ((real_inner_comm _ _).trans h.wz)]
    abel
  unfold Four.long
  have ha (v : V) (hv : Has D v) : RootTest.miss (Has D) ((2:ℝ) • v) = 0 :=
    RootTest.zero_iff.mpr ((has_smul two_ne_zero).mpr hv)
  rw [ha _ a,ha _ b,ha _ c,ha _ z,h₀.signed a (by simp [inner_add_right,h.uv,h.uw,h.uz]),
    h₁.signed a (by simp [inner_sub_right,inner_add_right,h.uv,h.uw,h.uz]),
    h₂.signed a (by simp [inner_sub_right,inner_add_right,h.uv,h.uw,h.uz]),
    h₃.signed a (by simp [inner_sub_right,inner_add_right,h.uv,h.uw,h.uz])]
  norm_num
end
end PolarHeat.Enlarged
