/-
Rescale the simplex and convert the ordered-difference mass to the A-family test.
-/
import PolarHeat.ShiftedChain
import PolarHeat.IrreducibleTable

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

namespace Simplex
variable (h : Simplex ρ p)
include h

theorem dual (hm : 4 ≤ m) (hs : space p = ⊤) :
    TypeA.Frame ρ⁻¹ (fun i => ρ⁻¹ • p i) := by
  have hp := h.pos
  refine ⟨hm,by positivity,?_,?_⟩
  · intro i j
    rw [TypeA.atIndex,rescale,inv_inv,smul_inv_smul₀ hp.ne',real_inner_smul_right,
      h.gram,inv_mul_cancel_left₀ hp.ne']
    rfl
  apply top_unique
  rw [← hs,space,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have e := (space (fun i => ρ⁻¹ • p i)).smul_mem ρ (space_mem _ i)
  rwa [smul_inv_smul₀ hp.ne'] at e

theorem family (hm : 4 ≤ m) (hs : space p = ⊤)
    (hi : ∀ x ∈ roots R, ∃ i j, i ≠ j ∧ x = p i - p j)
    {M : ℝ} (hp : 0 < M) (hd : ∀ i j, i ≠ j → mult R (p i-p j) = M) :
    Nonempty (Cartan R) := by
  have he : Equiaxial ρ (1/m) p := ⟨h.pos,h.gram⟩
  refine ⟨.a (m := M) ⟨h.dual hm hs,hp,?_⟩⟩
  intro g hg hz
  rw [he.row hi hd hg hz]
  simp only [TypeA.root,rescale,inv_inv,← smul_sub,smul_inv_smul₀ h.pos.ne']

end Simplex

end
end PolarHeat.Dynkin
