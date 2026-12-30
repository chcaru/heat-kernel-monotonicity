/-
A dominance bound on every point of the orbit is stable under changing representatives.
-/
import PolarHeat.WeylRepresentatives

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

theorem group.root (f : Oriented R q) (g : group R) (ha : a ∈ roots R) :
    g.val a ∈ roots R :=
  group.generate (P := fun T => T a ∈ roots R) ha
    (fun i _ _ => f.closed (show (R i).a ∈ roots R from ⟨i,.inl rfl⟩)) g.property

def Below (R : ι → Factor V) (q v u : V) : Prop :=
  ∀ g : group R, u - g.val v ∈ cone R q

omit [Fintype ι] in
lemma Below.moved (h : Below R q v u) (hx : x ∈ orbit R v) : Below R q x u := by
  obtain ⟨g,rfl⟩ := hx
  exact fun k => h (k*g)

omit [Fintype ι] in
lemma Below.simple (h : Below R q v u) : u-v ∈ cone R q := h 1

omit [Fintype ι] in
lemma Below.trans (h : Below R q v u) (hx : Below R q x v) : Below R q x u := by
  intro g
  rw [← sub_add_sub_cancel u v _]
  exact (cone R q).add_mem h.simple (hx g)

lemma cone_positive (ha : a ∈ pos R q) (ht : ∃ m : ℤ, t = m) (hp : 0 ≤ t) :
    t • a ∈ cone R q := by
  have he : a ∈ cone R q :=
    Dynkin.generate (P := fun v => v ∈ cone R q)
      (fun _ h => Submodule.subset_span h) (fun _ _ => (cone R q).add_mem) ha
  obtain ⟨m,rfl⟩ := ht
  have hm : 0 ≤ m := by exact_mod_cast hp
  rw [← Int.toNat_of_nonneg hm,Int.cast_natCast,Nat.cast_smul_eq_nsmul]
  exact (cone R q).smul_mem _ he

end
end PolarHeat.Harmonic
