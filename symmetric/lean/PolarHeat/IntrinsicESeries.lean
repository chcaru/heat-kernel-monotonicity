/-
The E6, E7 and E8 entries for every geometric realization, with equality of the full signed supports.
-/
import PolarHeat.EReflection
import PolarHeat.IrreducibleTable

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {n l i j : ℕ} {v : ℕ → V} {ρ : ℝ}

namespace Prong
open Exceptional

variable (h : Prong R q 2 l v b) (f : Frame R q)
include h f

theorem in_orbit (hp : 0 < ρ) (he : ‖v 0‖^2 = 2*ρ) (hx : x ∈ roots R) :
    ∃ i : Fin (l+4), ρ⁻¹ • x ∈ Exceptional.support (axes ρ v b) i := by
  have d := h.diagram f hp he
  refine f.orbit (P := fun y => ∃ i : Fin (l+4), ρ⁻¹ • y ∈ Exceptional.support (axes ρ v b) i)
    ?_ (fun _ ha h2 => (h.reduced_at f (by omega) ha h2).elim) ?_ ?_ hx
  · intro a ha
    obtain ⟨i,rfl⟩ := h.onto ha
    exact ⟨i,vertex i,.start,vertex_value _ i⟩
  · rintro a ⟨i,hi⟩
    rw [smul_neg]
    exact ⟨i,opposite d hi⟩
  rintro a ha y _ ⟨i,hi⟩
  obtain ⟨j,rfl⟩ := h.onto ha
  exact ⟨i,by rw [← h.rotate f hp he];exact d.stable _ hi⟩

theorem entry (t : ESeries (l+4)) : Nonempty (Cartan R) := by
  have hv := (h.vertex 0 (by omega)).1.1
  let ρ := ‖v 0‖^2/2
  have hn := norm_pos_iff.mpr (f.ne hv)
  have hp : 0 < ρ := by unfold ρ;positivity
  have he : ‖v 0‖^2 = 2*ρ := by unfold ρ;ring
  refine ⟨.exceptional (m := mult R (v 0)) t (h.diagram f hp he)
    ⟨f.toSimple,f.active.mpr hv,?_,?_⟩⟩
  · intro j
    rw [← f.count j]
    exact h.uniform f (by omega) ⟨j,Or.inl rfl⟩
  exact fun x => ⟨fun hx => h.in_orbit f hp he hx,by
    rintro ⟨i,hi⟩
    exact h.orbit_mem f hp he i hi⟩

theorem exceptional (lo : 2 ≤ l) (hi : l ≤ 4) : Nonempty (Cartan R) := by
  interval_cases l
  · exact h.entry f .six
  · exact h.entry f .seven
  exact h.entry f .eight

end Prong

end
end PolarHeat.Dynkin
