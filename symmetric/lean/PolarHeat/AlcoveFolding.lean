/-
Every central coset has one representative in the closed chamber, nearest to every point of it.
-/
import PolarHeat.CentralLattices
import PolarHeat.WeylRepresentatives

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

lemma reflected (a x : V) : reflect a x = x - ⟪x,a⟫ • corootOf a := by
  rw [reflect_eq,height,corootOf,real_inner_smul_right,smul_smul,mul_comm]

lemma stable (g : group R) (p : CentralForm R L) (hx : InCell L x) : InCell L (g.val x) := by
  apply cell_iff.mpr
  intro y hy
  have hm : g.val.symm y ∈ L := group.period g⁻¹ p hy
  rw [g.val.inner_map_eq_flip]
  simpa using cell_iff.mp hx _ hm

variable [Fintype ι]

/-- The Weyl action on coweights modulo the coroot lattice is trivial. -/
theorem modulo (f : Arrangement R) (g : group R) (hx : x ∈ coweights R) :
    g.val x - x ∈ corootSpan R := by
  apply group.generate (P := fun T => T x - x ∈ corootSpan R) _ _ g.property
  · change x-x ∈ corootSpan R
    simp
  intro i T hT ih
  have ht : T x ∈ coweights R := group.period ⟨T,hT⟩ (central f) hx
  obtain ⟨k,hk⟩ := ht i
  change reflect (R i).a (T x) - x ∈ corootSpan R
  rw [reflected,sub_right_comm,hk,Int.cast_smul_eq_zsmul]
  exact (corootSpan R).sub_mem ih ((corootSpan R).smul_mem k (coroot_le.mp le_rfl i))

lemma closest (f : Oriented R q) (hx : Closed R q x) (hy : Closed R q y)
    (hz : z-y ∈ corootSpan R) : ‖x-y‖ ≤ ‖x-z‖ := by
  simpa using (difference f hx hy).2 _ hz

lemma representative_unique (f : Oriented R q) (hx : Closed R q x) (hy : Closed R q y)
    (he : x-y ∈ corootSpan R) : x = y := by
  have h := closest f hx hy he
  simpa [sub_eq_zero] using h

variable [FiniteDimensional ℝ V] [DiscreteTopology (corootSpan R)] [Finite (group R)]

theorem fold (f : Oriented R q) (x : V) :
    ∃ y, Closed R q y ∧ ∃ g : group R, g.val x - y ∈ corootSpan R := by
  obtain ⟨z,hz⟩ := exists_nearest (corootSpan R) x
  obtain ⟨y,⟨g,rfl⟩,hy⟩ := dominant_rep f (x-z)
  have p := simply f.toArrangement
  exact ⟨_,⟨hy,stable g p hz.translate⟩,g,by simpa using group.period g p hz.1⟩

theorem representative (f : Oriented R q) (hx : x ∈ coweights R) :
    ∃! y, Closed R q y ∧ x-y ∈ corootSpan R := by
  obtain ⟨y,hy,g,hg⟩ := fold f x
  have he : x-y ∈ corootSpan R := by
    simpa using (corootSpan R).sub_mem hg (modulo f.toArrangement g hx)
  refine ⟨y,⟨hy,he⟩,fun z hz => representative_unique f hz.1 hy ?_⟩
  simpa using (corootSpan R).sub_mem he hz.2

end Alcove

end
end PolarHeat.Harmonic
