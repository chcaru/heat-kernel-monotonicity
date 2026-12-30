/-
Strict late radial rise at the specified three-block point for all d ≥ 4.
-/
import PolarHeat.BlockDerivative
import PolarHeat.SixRise

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

namespace Blocks

variable {n d k l : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V} {i j : Fin n}
    {L : Submodule ℤ V} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}

theorem rise (h : Family r m e R) (law : Harmonic.Law L R D) (hd : 4 ≤ index e L) :
    let x := assemble e (values (index e L) (n / index e L))
    InCell L x ∧ ∀ᶠ t in atTop, 0 < fderiv ℝ (D.profile t) x x := by
  let f := h.model law.form
  have ha := h.index_dvd f.lo f.hi
  have ht : 0 < n := by have := h.rank;omega
  have g : Sizes n (index e L) (n / index e L) :=
    ⟨hd,Nat.mul_div_cancel' ha,Nat.div_pos (Nat.le_of_dvd ht ha) (by omega)⟩
  refine ⟨g.cell h.toFrame f.lo f.hi,?_⟩
  rcases h.terms law with ⟨hs,-⟩ | ⟨_,he⟩
  · unfold SmallDegree at hs;omega
  exact he.radial g.positive_derivative (g.radial h.toFrame)

end Blocks
end
end PolarHeat.TypeA
