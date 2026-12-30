/-
The closed affine alcove meets every orbit exactly once.
-/
import PolarHeat.TiedCoroots

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

namespace Alcove

variable [Fintype ι]

def Equivalent (R : ι → Factor V) (x y : V) :=
  ∃ g : group R, g.val x - y ∈ corootSpan R

lemma conjugate (f : Oriented R q) (hx : Equivalent R u x) (hy : Equivalent R u y) :
    Equivalent R x y := by
  obtain ⟨g,hg⟩ := hx
  obtain ⟨k,hk⟩ := hy
  let t := k*g⁻¹
  have he : t.val (g.val u) = k.val u := by
    change k.val (g.val.symm (g.val u)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hm := group.period t (simply f.toArrangement) hg
  rw [map_sub,he] at hm
  exact ⟨t,by simpa using (corootSpan R).sub_mem hk hm⟩

lemma unique (f : Oriented R q) (hx : Closed R q x) (hy : Closed R q y)
    (he : Equivalent R x y) : y = x := by
  obtain ⟨g,hg⟩ := he
  have hm := stable g (simply f.toArrangement) hx.2
  have ho := same_cell f.toArrangement hm hy.2 hg
  exact orbit_unique f hx.1 hy.1 (orbit_trans ⟨g,rfl⟩ ho)

theorem fundamental [FiniteDimensional ℝ V] [DiscreteTopology (corootSpan R)]
    [Finite (group R)] (f : Oriented R q) (x : V) :
    ∃! y, Closed R q y ∧ Equivalent R x y := by
  obtain ⟨y,hy,he⟩ := fold f x
  exact ⟨y,⟨hy,he⟩,fun _ hz => unique f hy hz.1 (conjugate f he hz.2)⟩

end Alcove

end
end PolarHeat.Harmonic
