/-
The middle double edge gives the F4 entry in either orientation.
-/
import PolarHeat.FourRecovery

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Grid
open Exceptional
variable {n : ℕ} {u : Fin n → V} {w α β τ : Row n} {ρ : ℝ}
    {B D S T : List (Row n)}

namespace F4
variable {A A' C D' : V}

variable {d : V}

theorem directed (f : Frame R q) (ha : a ∈ base R q) (hb : b ∈ base R q)
    (hc : c ∈ base R q) (hd : d ∈ base R q)
    (full : ∀ x, x ∈ base R q ↔ x = a ∨ x = b ∨ x = c ∨ x = d)
    (e₁ : Bond a b 1) (e₂ : Bond b c 2) (e₃ : Bond c d 1)
    (hac : ⟪a,c⟫ = 0) (had : ⟪a,d⟫ = 0) (hbd : ⟪b,d⟫ = 0) : Nonempty (Cartan R) := by
  obtain ⟨ab,ea⟩ := e₁.metric (f.ne ha.1.1) (f.ne hb.1.1)
  obtain ⟨bc,eb⟩ := e₂.metric (f.ne hb.1.1) (f.ne hc.1.1)
  obtain ⟨cd,ec⟩ := e₃.metric (f.ne hc.1.1) (f.ne hd.1.1)
  have hp : 0 < ‖c‖^2 / 2 := half_pos (pow_pos (norm_pos_iff.mpr (f.ne hc.1.1)) _)
  obtain ⟨A,B,C,D,s,e,f',g,h⟩ := construct hp (a := a) (b := b) (c := c) (d := d)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hac had hbd
  exact entry s f fun x => by rw [full,e,f',g,h]

theorem middle {v : ℕ → V} (f : Frame R q) (h : Chain R q 3 v) (ht : Exhausts R q 3 v)
    (ha : Bond (v 0) (v 1) 1) (e : Edge (v 1) (v 2) 2) (hb : Bond (v 2) (v 3) 1) :
    Nonempty (Cartan R) := by
  have h0 := h.vertex 0 (by decide)
  have h1 := h.vertex 1 (by decide)
  have h2 := h.vertex 2 (by decide)
  have h3 := h.vertex 3 (by decide)
  have hall (x) : x ∈ base R q ↔ x = v 0 ∨ x = v 1 ∨ x = v 2 ∨ x = v 3 := by
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := ht _ hx
      interval_cases i <;> simp
    rintro (rfl|rfl|rfl|rfl) <;> assumption
  have he := h.skip 0 2 (by decide) (by decide)
  have hg := h.skip 0 3 (by decide) (by decide)
  have hk := h.skip 1 3 (by decide) (by decide)
  rcases e with e|e
  · exact directed f h0 h1 h2 h3 hall ha e hb he hg hk
  exact directed f h3 h2 h1 h0 (fun x => by rw [hall];tauto) hb.flip e ha.flip
    (by rwa [real_inner_comm]) (by rwa [real_inner_comm]) (by rwa [real_inner_comm])

end F4

end Grid

end
end PolarHeat.Dynkin
