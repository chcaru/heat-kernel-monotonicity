/-
All roots required by the signed support really occur in the given geometry.
-/
import PolarHeat.SignedPattern

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

namespace Signed
variable {n : ℕ} {b : Fin (n+1) → V} {s l M : ℝ}

theorem pattern (d : ClassicalType.Family ρ s l M b R) (h : Arrangement R) :
    Pattern (roots R) (rescale ρ ∘ b) := by
  have e := d.frame
  have ha := (d.check h.toSimple (root_or_zero R)).mp
    (fun k => Or.inr ⟨k,Or.inl rfl⟩)
  refine ⟨d.rank,?_,?_,?_,fun _ => pattern_bound d h⟩
  · intro hn
    rcases d.small hn with hs|hl
    · exact Or.inl ((ha.1 hs 0).resolve_left (e.axis_ne 0))
    exact Or.inr ((ha.2.1 hl 0).resolve_left (smul_ne_zero two_ne_zero (e.axis_ne 0)))
  · intro i j hij
    have hd := (ha.2.2 i j hij).1
    simp only [rescale,smul_sub] at hd
    exact hd.resolve_left (e.ne hij)
  intro i j hij
  have hd := (ha.2.2 i j hij).2
  simp only [rescale,smul_add] at hd
  apply hd.resolve_left
  intro hz
  have hv := e.plus_sq hij
  simp only [Function.comp_apply,rescale] at hv
  rw [hz,norm_zero,zero_pow (by decide)] at hv
  exact (mul_pos two_pos e.pos).ne hv

theorem reciprocal_span (d : ClassicalType.Chart ρ b) :
    space (rescale ρ ∘ b) = ⊤ := by
  apply top_unique
  rw [← d.spans,space,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have e := (space (rescale ρ ∘ b)).smul_mem ρ (space_mem _ i)
  rwa [Function.comp_apply,rescale,smul_inv_smul₀ d.positive.ne'] at e

end Signed
end
end PolarHeat.Dynkin
