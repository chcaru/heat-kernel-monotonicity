/-
The entire F₄ panel group preserves each length, including an absent one.
-/
import PolarHeat.LengthStabilizer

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

lemma basic.scale (h : basic D A B C Z) (hr : r ≠ 0) :
    basic D (rescale r A) (rescale r B) (rescale r C) (rescale r Z) := by
  simpa only [basic,rescale,← smul_add,← smul_sub,has_smul (inv_ne_zero hr)] using h

lemma quad_scale (h : Quad r A B C Z) :
    Quad r⁻¹ (rescale r A) (rescale r B) (rescale r C) (rescale r Z) := by
  have hr := h.pos
  refine ⟨inv_pos.mpr hr,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [rescale,norm_smul,mul_pow,Real.norm_of_nonneg (inv_pos.mpr hr).le,
      real_inner_smul_left,real_inner_smul_right,h.hu,h.hv,h.hw,h.hz,h.uv,h.uw,h.uz,
      h.vw,h.vz,h.wz] <;> field_simp

theorem four_group (h : Quad r A B C Z) :
    let D := reflections (axes A B C Z)
    let f := Four.short (rescale r A) (rescale r B) (rescale r C) (rescale r Z)
    let l := Four.long (rescale r A) (rescale r B) (rescale r C) (rescale r Z)
    f (RootTest.miss (Has D)) = 0 ∧ l (RootTest.miss (Has D)) = 0 ∧
    ∀ T ∈ D, ∀ g : V → ℝ, Function.Even g →
      f (g ∘ T) = f g ∧ l (g ∘ T) = l g := by
  intro D f l
  have a := (initial A B C Z).scale h.pos.ne'
  exact ⟨a.short (quad_scale h),a.long (quad_scale h),fun _ ht _ hg =>
    ⟨preserves (s := f) (fun _ hw _ he => (((h.action hw).scale r).orbits he).1) ht _ hg,
      preserves (s := l) (fun _ hw _ he => (((h.action hw).scale r).orbits he).2) ht _ hg⟩⟩
end
end PolarHeat.Enlarged
