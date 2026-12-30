/-
The root normal is stationary at the designated cut for every positive time.
-/
import PolarHeat.RootProjection
import PolarHeat.RadialModel
import PolarHeat.CoupledPoint

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Bridge

variable {ι τ : Type} [Fintype ι] {R : ι → Factor V} {weight : ℝ → ℝ}
    {L Q H : Submodule ℤ V} {G : V → ℝ → V → ℝ} {W : τ → V}
    {c x v w z : V}

open Deck
variable {K U : ℝ → V → ℝ} {ξ : V} {i j : ι} {B C : ℝ}

namespace Coupled

omit [Fintype ι] in
theorem chosen (p : Periods R L Q) (z : V) (i : ι) :
    ⟪(R i).a,cutPoint z (Deck.part R z i)⟫ = ⟪(R i).a,z⟫ := by
  rw [cutPoint,inner_add_right,real_inner_smul_right,real_inner_smul_right,p.on_axis]
  ring

variable [FiniteDimensional ℝ V]

theorem normal (p : Periods R L Q) (h : PolarData L R K)
    (hz : z ∈ L) {t : ℝ} (ht : 0 < t) (i : ι) :
    fderiv ℝ (K t) (cutPoint z (Deck.part R z i)) (Deck.part R z i) = 0 := by
  have hs : (R i).Singular (cutPoint z (Deck.part R z i)) := by
    obtain ⟨n,hn⟩ := p.integral z hz i
    rw [Factor.Singular,Factor.phase,chosen p,hn,mul_comm,Real.sin_int_mul_pi]
  have he := h.normal t ht i _ hs
  simp only [Deck.part,Deck.axis,map_smul,smul_eq_mul] at he ⊢
  rw [he,mul_zero,mul_zero]

end Coupled
end
end PolarHeat
