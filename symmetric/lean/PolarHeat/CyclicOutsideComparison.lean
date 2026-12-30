/-
Concavity of the vertex length gives the exact minimum outside the coroot lattice.
-/
import PolarHeat.CyclicOutsideVertex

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

namespace Frame
variable (h : Frame r e)
include h

lemma outside_lower (lo : coroots e ≤ L) (hi : L ≤ weights e)
    (hs : vertex e s ∈ L) (hp : 0 < s.card) (hl : s.card < n) :
    let k := n / index e L
    r * (k * ((n:ℝ)-k) / n) ≤ ‖vertex e s‖^2 := by
  intro k
  have h₁ : (k:ℝ) ≤ s.card := by
    exact_mod_cast Nat.le_of_dvd hp ((h.extra lo hi).mp hs)
  have h₂ : (k:ℝ) ≤ (n:ℝ) - s.card := by
    rw [← Nat.cast_sub hl.le]
    have hc : vertex e sᶜ ∈ L := by rw [h.complement];exact L.neg_mem hs
    have hh := (h.extra lo hi).mp hc
    rw [card_compl,Fintype.card_fin] at hh
    exact_mod_cast Nat.le_of_dvd (Nat.sub_pos_of_lt hl) hh
  rw [h.norm]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  have hn := h.size
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

end Frame

end
end PolarHeat.TypeA
