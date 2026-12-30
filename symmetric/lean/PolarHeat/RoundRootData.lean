/-
The two axes give distinct, isolated roots with independent radii and positive matching multiplicities.
-/
import PolarHeat.RoundAxes

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

open Frames PDE Deck
namespace RoundRoot

variable (u : UnitVec F)

lemma nonzero (hr : 0 < r) (hρ : 0 < ρ) (i : Bool) : (roots u r ρ i).a ≠ 0 := by
  intro he
  have hh := size (r := r) (ρ := ρ) u
  cases i
  · have ha := hh.2
    rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ha
    exact (show 0 < (ρ*π)⁻¹ ^ 2 by positivity).ne ha
  have ha := hh.1
  rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0)] at ha
  exact (show 0 < (r*π)⁻¹ ^ 2 by positivity).ne ha

lemma orthogonal (i j : Bool) (h : i ≠ j) :
    ⟪(roots u r ρ i).a,(roots u r ρ j).a⟫ = 0 := by
  cases i <;> cases j <;> simp_all [roots,WithLp.prod_inner_apply]

lemma simple [FiniteDimensional ℝ F] (hr : 0 < r) (hρ : 0 < ρ) (hd : 2 ≤ finrank ℝ F) :
    Simple (roots u r ρ) := by
  constructor
  · intro i
    have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [u.property];norm_num)
    have he := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hn] at he
    change 0 < (finrank ℝ (ℝ ∙ u.val)ᗮ : ℝ)
    exact_mod_cast (show 0 < finrank ℝ (ℝ ∙ u.val)ᗮ by omega)
  intro i j he
  by_contra hn
  have h₀ := orthogonal (r := r) (ρ := ρ) u i j hn
  rcases he with h|h
  · rw [h,inner_self_eq_zero] at h₀
    exact nonzero u hr hρ _ h₀
  rw [h,inner_neg_left,neg_eq_zero,inner_self_eq_zero] at h₀
  exact nonzero u hr hρ _ h₀

lemma matched (r : ℝ) : Deck.Match (roots u r r) true false :=
  ⟨by decide,fun j h => orthogonal u _ _ h.symm,fun j h => orthogonal u _ _ h.symm,
    (size (r := r) (ρ := r) u).1.trans (size (r := r) (ρ := r) u).2.symm,rfl⟩
end RoundRoot
end
end PolarHeat.Round
