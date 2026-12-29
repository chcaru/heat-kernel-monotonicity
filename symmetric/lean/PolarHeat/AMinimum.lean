/-
All minimizers of the type A dispersion, including possible ties.
-/
import PolarHeat.ADispersion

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

open Harmonic Spacing


namespace Weights
variable (h : Weights r m e R)
include h

lemma bound (hx : integerOn (coroots e) x) (hn : x ≠ 0) :
    minimum n r m ≤ energy R x ∧ (energy R x = minimum n r m →
    ∃ i, x = rescale r (e i) ∨ x = -rescale r (e i)) := by
  obtain ⟨i,j,hi⟩ := h.spread hn
  obtain ⟨hb,hq⟩ := summary (spacing hx) (h.centered x) hi
  have hl := mul_le_mul_of_nonneg_left hb (show 0 ≤ m/4 by have := h.mult; positivity)
  have hp : 0 < 2*(n:ℝ) := by have := h.size; positivity
  have hi := div_le_div_of_nonneg_right (hb.trans (compare (spacing hx))) hp.le
  have hg : r * minimum n r m = 2*((n:ℝ)-1)/(2*n)+m/4*(2*((n:ℝ)-1)) := by
    rw [minimum,mul_div_cancel₀ _ h.pos.ne'];ring
  constructor
  · apply le_of_mul_le_mul_left _ h.pos
    rw [hg,h.formula]
    exact add_le_add hi hl
  intro he
  have hs := h.formula x
  rw [he,hg] at hs
  obtain ⟨p,hp'⟩ := hq ((div_le_div_iff_of_pos_right hp).mp (by linarith))
  refine ⟨p,?_⟩
  rcases hp' with ha|ha
  · exact Or.inl (h.unique (ha.trans (h.vector _).symm))
  right
  apply h.unique
  rw [ha,← h.vector]
  ext1 u
  simp [projection]

lemma attained : Attained (coroots e) R (minimum n r m) := by
  let i : Fin n := ⟨0,by have := h.rank; omega⟩
  exact ⟨fun _ hx hn => (h.bound hx hn).1,
    _,fun _ hz => h.q_int hz i,h.spike_nonzero i,h.on_spike i⟩

end Weights
end
end PolarHeat.TypeA
