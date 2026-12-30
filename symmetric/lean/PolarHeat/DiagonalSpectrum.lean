/-
The complex spectrum consists exactly of the nonempty levels, with no continuous spectrum.
-/
import PolarHeat.ShiftedLevels

open Filter Finset
open scoped Topology InnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Submodule ℂ H} {S : ℝ → Submodule ℂ H}
    {x y u v : H} {s t : ℝ} {z : ℂ}

namespace Diagonal
variable (d : Diagonal J S)
include d

variable [CompleteSpace H]

theorem regular (h : DiscreteLevels S) (he : ∀ t, S t ≠ ⊥ → (t:ℂ) ≠ z) :
    RegularPoint J (MatrixGraph J S) z := by
  obtain ⟨C,hC,hc⟩ := h.bound z
  have hs (y : H) (hy : y ∈ J) :
      ∃ x, (x,y + z • x) ∈ MatrixGraph J S ∧ ‖x‖ ≤ C * ‖y‖ := by
    obtain ⟨x,hx,hn,hu⟩ := d.multiplier (c := fun t => ((t:ℂ)-z)⁻¹) hc hC y
    refine ⟨x,⟨hx,J.add_mem hy (J.smul_mem _ hx),?_⟩,hn⟩
    intro t u ht
    dsimp only
    by_cases hh : S t = ⊥
    · rw [hh,Submodule.mem_bot] at ht
      simp [ht]
    have hz := sub_ne_zero.mpr (he t hh)
    rw [inner_add_right,inner_smul_right,hu t u ht]
    field_simp
    ring
  constructor
  · intro y hy
    obtain ⟨x,hx,_⟩ := hs y hy
    exact ⟨x,hx,fun _ h' => d.shifted_unique he h' hx⟩
  refine ⟨C,hC,fun x y hx => ?_⟩
  have hy : y ∈ J := by
    have hk : y + z • x ∈ J := hx.2.1
    exact (J.add_mem_iff_left (J.smul_mem z hx.1)).mp hk
  obtain ⟨v,hv,hn⟩ := hs y hy
  rwa [d.shifted_unique he hx hv]

theorem spectrum (h : DiscreteLevels S) (z : ℂ) :
    ¬ RegularPoint J (MatrixGraph J S) z ↔ ∃ t, S t ≠ ⊥ ∧ (t:ℂ) = z := by
  constructor
  · intro hn
    by_contra! he
    exact hn (d.regular h he)
  rintro ⟨t,ht,rfl⟩
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
  exact d.failure hx hn

end Diagonal

end
end PolarHeat.Harmonic
