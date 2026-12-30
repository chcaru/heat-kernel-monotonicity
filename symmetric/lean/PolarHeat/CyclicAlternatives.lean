/-
Sharp bound and equality for all frequencies outside the fundamental orbits.
-/
import PolarHeat.OppositeEnds

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

namespace Weights
variable (h : Weights r m e R)
include h

lemma compare : r * highest n r m = 2 * (r * minimum n r m) + 2 * (1/(n:ℝ)) := by
  rw [highest,minimum,mul_div_cancel₀ _ h.pos.ne',mul_div_cancel₀ _ h.pos.ne']
  have := h.size
  field_simp
  ring

theorem two_layers (hp : 0 < s.card) (hn : s.card < n) (hy : integerOn (coroots e) y)
    (ha : Above e s y) (hz : y ≠ 0) :
    highest n r m ≤ energy R (omega r e s+y) ∧
      (energy R (omega r e s+y) = highest n r m → Pair r e (omega r e s+y)) := by
  obtain ⟨h₁,e₁⟩ := h.bound (h.charge s).root (h.omega_ne hp hn)
  obtain ⟨h₂,e₂⟩ := h.bound hy hz
  have hc := ha.cross hp hn h.toFrame hy hz
  have h₃ := mul_le_mul_of_nonneg_left h₁ h.pos.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ h.pos.le
  have hb := h.split ha
  have hd := h.compare
  constructor
  · apply le_of_mul_le_mul_left _ h.pos
    linarith only [hb,hd,h₃,h₄,hc]
  intro he
  rw [he] at hb
  refine h.opposite (e₁ (mul_left_cancel₀ h.pos.ne' ?_)) (e₂ (mul_left_cancel₀ h.pos.ne' ?_)) ?_
    <;> linarith only [hb,hd,h₃,h₄,hc]

theorem alternatives (hx : integerOn (coroots e) x) (hn : x ≠ 0) :
    (∃ s : Finset (Fin n), 0 < s.card ∧ s.card < n ∧ x = omega r e s) ∨
    (highest n r m ≤ energy R x ∧ (energy R x = highest n r m → Pair r e x)) := by
  obtain ⟨s,y,hp,hs,rfl,hy,ha⟩ := h.layer hx hn
  by_cases hz : y = 0
  · exact Or.inl ⟨s,hp,hs,by rw [hz,add_zero]⟩
  exact Or.inr (h.two_layers hp hs hy ha hz)

end Weights
end
end PolarHeat.TypeA
