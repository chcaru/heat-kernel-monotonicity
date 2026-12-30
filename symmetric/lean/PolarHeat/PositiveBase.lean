/-
A regular height selects an obtuse spanning set of indecomposable positive roots.
-/
import PolarHeat.AcuteRoots
import PolarHeat.SimplePeriods

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

structure Oriented (R : ι → Factor V) (q : V) : Prop extends Arrangement R where
  regular : ∀ x ∈ roots R, ⟪x,q⟫ ≠ 0

structure Frame (R : ι → Factor V) (q : V) : Prop extends System R, Oriented R q

theorem Arrangement.orient (h : Arrangement R) : ∃ q, Oriented R q := by
  obtain ⟨q,hq⟩ := ADE.separating finite (fun _ => h.ne)
  exact ⟨q,h,hq⟩

theorem System.frame (h : System R) : ∃ q, Frame R q := by
  obtain ⟨q,hq⟩ := ADE.separating finite (fun _ => h.ne)
  exact ⟨q,h,hq⟩

def pos (R : ι → Factor V) (q : V) := {x | x ∈ roots R ∧ 0 < ⟪x,q⟫}
def base (R : ι → Factor V) (q : V) :=
  {x | x ∈ pos R q ∧ ∀ a ∈ pos R q, ∀ b ∈ pos R q, x ≠ a+b}

theorem base_finite : (base R q).Finite := finite.subset fun _ h => h.1.1

theorem generate {P : V → Prop} (hp : ∀ a ∈ base R q, P a)
    (add : ∀ x y, P x → P y → P (x+y)) (hx : x ∈ pos R q) : P x := by
  by_contra h
  let U := {v | v ∈ pos R q ∧ ¬P v}
  have hu : U.Finite := (finite (R := R)).subset fun _ h => h.1.1
  obtain ⟨v,hv,hm⟩ := hu.isCompact.exists_isMinOn ⟨x,hx,h⟩
    (f := fun v => ⟪v,q⟫) (by fun_prop)
  apply hv.2
  apply hp
  refine ⟨hv.1,?_⟩
  rintro a ha b hb rfl
  apply hv.2
  apply add
  · by_contra hn
    have h : ⟪a+b,q⟫ ≤ ⟪a,q⟫ := hm (show a ∈ U from ⟨ha,hn⟩)
    rw [inner_add_left] at h; linarith [hb.2]
  by_contra hn
  have h : ⟪a+b,q⟫ ≤ ⟪b,q⟫ := hm (show b ∈ U from ⟨hb,hn⟩)
  rw [inner_add_left] at h; linarith [ha.2]

namespace Oriented
variable (f : Oriented R q)
include f

theorem sign (hx : x ∈ roots R) : x ∈ pos R q ∨ -x ∈ pos R q := by
  rcases (f.regular x hx).lt_or_gt with e|e
  · exact Or.inr ⟨neg hx,by rw [inner_neg_left];linarith⟩
  exact Or.inl ⟨hx,e⟩

theorem obtuse (ha : a ∈ base R q) (hb : b ∈ base R q) (hn : a ≠ b) : ⟪a,b⟫ ≤ 0 := by
  by_contra! hp
  have hd := f.difference ha.1.1 hb.1.1 hn hp
  rcases f.sign hd with h|h
  · exact ha.2 _ h _ hb.1 (sub_add_cancel ..).symm
  rw [neg_sub] at h
  exact hb.2 _ h _ ha.1 (sub_add_cancel ..).symm

theorem all {P : V → Prop} (hp : ∀ a ∈ base R q, P a)
    (add : ∀ x y, P x → P y → P (x+y)) (hn : ∀ x, P x → P (-x)) (hx : x ∈ roots R) :
    P x := by
  rcases f.sign hx with h|h
  · exact generate hp add h
  simpa using hn _ (generate hp add h)

end Oriented

namespace Frame
variable (f : Frame R q)
include f

theorem span : Submodule.span ℝ (base R q) = ⊤ := by
  refine top_unique ?_
  rw [← f.full,Deck.curved,Submodule.span_le]
  rintro v ⟨i,rfl⟩
  let D := Submodule.span ℝ (base R q)
  exact f.all (P := fun x => x ∈ D) (fun _ h => Submodule.subset_span h)
    (fun _ _ => D.add_mem) (fun _ => D.neg_mem) ⟨i,Or.inl rfl⟩

theorem nonempty : (base R q).Nonempty := by
  obtain ⟨i⟩ := f.some
  exact f.all (P := fun _ => (base R q).Nonempty) (fun a h => ⟨a,h⟩)
    (fun _ _ h _ => h) (fun _ h => h) (x := (R i).a) ⟨i,Or.inl rfl⟩

end Frame

end
end PolarHeat.Dynkin
