/-
Signed support, reflection invariance and integral Cartan pairings of the realized system.
-/
import PolarHeat.AxisOrbit
import PolarHeat.ConnectedBlock
import PolarHeat.SignedCorootsSet

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

def roots (R : ι → Factor V) : Set V := {x | ∃ i, x = (R i).a ∨ x = -(R i).a}

def mult (R : ι → Factor V) (x : V) := mass R (atom x)

structure Arrangement (R : ι → Factor V) : Prop extends Simple R where
  nz : ∀ i, (R i).a ≠ 0
  inv : Weyl R
  integral : ∀ x ∈ roots R, ∀ y ∈ roots R, ∃ n : ℤ, height x y = n

theorem arrangement (p : CentralForm R L) (w : Weyl R) : Arrangement R := by
  refine ⟨p.toSimple,p.nonzero,w,?_⟩
  rintro _ ⟨i,hi⟩ _ ⟨j,hj⟩
  obtain ⟨n,hn⟩ := p.upper j _ (coroot_le.mp p.lower i)
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact ⟨n,hn⟩
  · exact ⟨-n,by rw [height,inner_neg_left,hn,Int.cast_neg]⟩
  · exact ⟨-n,by simp [height,corootOf,inner_neg_right,← hn]⟩
  · exact ⟨n,by simp [height,corootOf,← hn]⟩

structure System (R : ι → Factor V) : Prop extends Arrangement R, Deck.RootConnected R

theorem system (p : CentralForm R L) (w : Weyl R) (h : Deck.RootConnected R) : System R :=
  ⟨arrangement p w,h⟩

omit [InnerProductSpace ℝ V] in
theorem finite : (roots R).Finite :=
  ((Set.finite_range fun i => (R i).a).union (Set.finite_range fun i => -(R i).a)).subset
    (by rintro _ ⟨i,rfl|rfl⟩
        · exact Or.inl ⟨i,rfl⟩
        exact Or.inr ⟨i,rfl⟩)

omit [Fintype ι] [InnerProductSpace ℝ V] in
theorem neg (hx : x ∈ roots R) : -x ∈ roots R := by
  obtain ⟨i,rfl|rfl⟩ := hx
  · exact ⟨i,Or.inr rfl⟩
  exact ⟨i,Or.inl (neg_neg _)⟩

omit [InnerProductSpace ℝ V] in
theorem mult_neg (R : ι → Factor V) (x : V) : mult R (-x) = mult R x := by
  unfold mult
  congr 1
  funext v
  unfold atom
  rw [neg_eq_iff_eq_neg,neg_inj]
  split_ifs <;> tauto

namespace Arrangement
variable (h : Arrangement R)
include h

theorem ne (hx : x ∈ roots R) : x ≠ 0 := by
  obtain ⟨i,rfl|rfl⟩ := hx <;> simp [h.nz i]

theorem count (i) : mult R (R i).a = (R i).m := h.singleton (LinearIsometryEquiv.refl ℝ V) i

theorem active : 0 < mult R x ↔ x ∈ roots R := by
  constructor
  · intro hx
    obtain ⟨i,hi,_⟩ := h.weight _ hx
    exact ⟨i,hi⟩
  rintro ⟨i,rfl|rfl⟩ <;> simp [h.count,mult_neg,h.positive]

omit [InnerProductSpace ℝ V] h in
theorem zero (hx : x ∉ roots R) : mult R x = 0 := by
  exact sum_eq_zero fun i _ => by simp [atom,show ¬ (x = (R i).a ∨ x = -(R i).a)
    from fun ha => hx ⟨i,ha⟩]

theorem symmetric (ha : a ∈ roots R) : InvariantMass R (reflect a) := by
  obtain ⟨i,rfl|rfl⟩ := ha
  · exact h.inv i
  rw [ClassicalType.Band.neg_reflect]
  exact h.inv i

theorem invariant (ha : a ∈ roots R) (x : V) : mult R (reflect a x) = mult R x := by
  unfold mult
  rw [← h.symmetric ha _ (atom_even _)]
  congr 1
  funext v
  unfold atom
  simp only [Function.comp_apply]
  have e : (reflect a x = reflect a v ∨ reflect a x = -reflect a v) ↔ (x = v ∨ x = -v) := by
    rw [← map_neg,(reflect a).injective.eq_iff,(reflect a).injective.eq_iff]
  split_ifs <;> tauto

theorem closed (ha : a ∈ roots R) (hx : x ∈ roots R) : reflect a x ∈ roots R := by
  rwa [← h.active,h.invariant ha,h.active]

end Arrangement

end
end PolarHeat.Dynkin
