/-
A sum and difference test detects the exact parity lattice and excludes a single half-turn.
-/
import PolarHeat.RoundRootData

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

def periods (r ρ : ℝ) := Deck.diagonal (roots u r ρ) true false

lemma test (hr : 0 < r) (hρ : 0 < ρ) (z : Two ℝ) :
    z ∈ periods u r ρ ↔ cos (r⁻¹ * z.fst + ρ⁻¹ * z.snd) = 1 ∧
      cos (r⁻¹ * z.fst - ρ⁻¹ * z.snd) = 1 := by
  rw [periods,Deck.diagonal,mem_span_pair,(axes u hr hρ).1,(axes u hr hρ).2,
    cos_eq_one_iff,cos_eq_one_iff]
  constructor
  · rintro ⟨j,k,rfl⟩
    refine ⟨⟨j,?_⟩,⟨k,?_⟩⟩ <;> simp [zsmul_eq_mul] <;> field_simp <;> ring
  rintro ⟨⟨j,hj⟩,⟨k,hk⟩⟩
  refine ⟨j,k,?_⟩
  apply (split ℝ).injective
  ext <;> simp [split,zsmul_eq_mul]
  · field_simp at hj hk
    apply mul_right_cancel₀ hρ.ne'
    linarith
  field_simp at hj hk
  apply mul_right_cancel₀ hr.ne'
  linarith

lemma locked (hr : 0 < r) : Lock (roots u r r) (periods u r r) true false := by
  refine ⟨matched u r,Submodule.subset_span (by simp),?_⟩
  rw [test u hr hr,(axes u hr hr).1]
  intro h
  have hh := h.1
  change cos (r⁻¹ * (r * π) + r⁻¹ * 0) = 1 at hh
  rw [inv_mul_cancel_left₀ hr.ne',mul_zero,add_zero,cos_pi] at hh
  norm_num at hh
end RoundRoot
end
end PolarHeat.Round
