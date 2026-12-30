/-
When the geometric multiplicities agree, the reciprocal sphere axes yield the complete signed root mass.
-/
import PolarHeat.ComponentLattice
import PolarHeat.EvenDispersion

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

namespace Flips

open ClassicalType
variable [Fintype ι] {n : ℕ} (e : Fin (n+1) ≃ ι) (p : Periods R L Q)
    (hi : isolated R i) (hc : ∀ j, Together R L i j)
include p hi hc

theorem weights (h : curved R = ⊤) (hm : ∀ j, (R j).m = (R i).m) :
    ClassicalType.Weights (‖axis R i‖^2) 0 (R i).m (axis R ∘ e) R := by
  refine ⟨chart e p hi hc h,(p.pos _).le,le_rfl,?_⟩
  intro g _
  rw [mass,← Equiv.sum_comp e]
  simp only [Function.comp_apply,dual_axis p hi hc,zero_mul,add_zero,zero_div]
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [hm (e j)]

end Flips
end
end PolarHeat.Deck
