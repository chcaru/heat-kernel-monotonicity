/-
All six reflection directions in G₂ come from the three panels.
-/
import PolarHeat.ReflectedDirections
import PolarHeat.HexLengthSystems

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

lemma hex_mate (h : HexFrame r u v) :
    reflect (u-v) v = (1/2:ℝ) • ((3:ℝ) • u-v) := by
  have hp := h.pos
  change (Mirror.mk (u-v) 0).linear v = _
  rw [Mirror.linear_eq]
  dsimp only
  rw [norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,h.first,h.last,h.ortho,
    show 2*(0-3*r)/(r-2*0+3*r) = -3/2 by ring_nf;field_simp]
  module

theorem hex_all (h : HexFrame r u v) :
    let P := RootTest.miss (Has (reflections ![u,v]))
    let A := rescale r u
    let B := rescale (3*r) v
    shortHex A B P = 0 ∧ longHex A B P = 0 := by
  let D := reflections ![u,v]
  have hu : Has D u := has_neg.mp (from_panel (w := ⟨-u,-1⟩) (Or.inl rfl))
  have hv : Has D v := from_panel (w := ⟨_,0⟩) (Or.inr (Or.inl rfl))
  have he : Has D (u-v) := from_panel (w := ⟨_,0⟩) (Or.inr (Or.inr ⟨0,rfl⟩))
  have hs := (has_smul (by norm_num : (1/2:ℝ) ≠ 0)).mp (hv.apply he (hex_mate h))
  have hr := h.pos
  have h₁ : Has D (rescale r u) := (has_smul (inv_ne_zero hr.ne')).mpr hu
  have h₂ : Has D (rescale (3*r) v) := (has_smul (inv_ne_zero (by positivity : 3*r ≠ 0))).mpr hv
  have h₃ : Has D (rescale r u-rescale (3*r) v) := by
    rw [← show (3*r)⁻¹ • ((3:ℝ) • u - v) = rescale r u-rescale (3*r) v by
      unfold rescale; module]
    exact (has_smul (by positivity)).mpr hs
  have h₄ : Has D (rescale r u-rescale r v) := by
    rw [rescale,rescale,← smul_sub]
    exact (has_smul (by positivity)).mpr he
  dsimp only
  unfold shortHex longHex
  rw [third_scaled]
  have ho (a : ℝ) : ⟪rescale r u,rescale a v⟫ = 0 := by
    simp [rescale,real_inner_smul_right,real_inner_smul_left,h.ortho]
  rw [RootTest.zero_iff.mpr ((has_smul two_ne_zero).mpr h₂),
    RootTest.zero_iff.mpr ((has_smul two_ne_zero).mpr h₁),
    (RootTest.pairs ..).mpr ⟨h₃,h₃.plus h₂ (ho _)⟩,
    (RootTest.pairs ..).mpr ⟨h₄,h₄.plus ((has_smul (inv_ne_zero hr.ne')).mpr hv) (ho _)⟩]
  norm_num
end
end PolarHeat.Enlarged
