/-
Unequal radii exclude a lock, while projection of the simultaneous period excludes a splitting.
-/
import PolarHeat.RoundLattice
import PolarHeat.SectorProjections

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

theorem unequal (hr : 0 < r) (hρ : 0 < ρ) (hne : r ≠ ρ) :
    ¬Deck.Decomposition (roots u r ρ) (periods u r ρ) := by
  intro d
  let R := roots u r ρ
  let L := periods u r ρ
  have hu : ¬ ∃ j, Lock R L true j := by
    rintro ⟨j,h⟩
    cases j
    · have he := h.length
      rw [(size (r := r) (ρ := ρ) u).1,(size (r := r) (ρ := ρ) u).2] at he
      apply hne
      exact mul_right_cancel₀ pi_ne_zero (inv_inj.mp
        ((sq_eq_sq₀ (by positivity) (by positivity)).mp he))
    exact h.ne rfl
  have hi : isolated R true := fun j hj => orthogonal u _ _ hj.symm
  let i : Piece R L := ⟨sector R L true,.inr (Set.mem_range_self _)⟩
  have hx : Deck.axis R true ∈ i.val :=
    i.val.smul_mem _ (together.refl R L true).mem
  have hy : Deck.axis R false ∈ i.valᗮ := by
    intro v hv
    change v ∈ sector R L true at hv
    rw [sector_block hu] at hv
    obtain ⟨b,rfl⟩ := hi.block_mem hv
    rw [Deck.axis,real_inner_smul_left,real_inner_smul_right,hi false (by decide),mul_zero,mul_zero]
  have hp : Deck.axis R true + Deck.axis R false ∈ L :=
    Submodule.subset_span (Set.mem_insert ..)
  have hf := d.projected i _ hp
  rw [map_add,starProjection_eq_self_iff.mpr hx,
    i.val.starProjection_apply_eq_zero_iff.mpr hy,add_zero] at hf
  rw [test u hr hρ,(axes u hr hρ).1] at hf
  have hh := hf.1
  change cos (r⁻¹ * (r*π) + ρ⁻¹ * 0) = 1 at hh
  rw [inv_mul_cancel_left₀ hr.ne',mul_zero,add_zero,cos_pi] at hh
  norm_num at hh

end RoundRoot
end
end PolarHeat.Round
