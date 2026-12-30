/-
Derivation of all candidate simple-root bases from the root axioms.
-/
import PolarHeat.BaseTypes

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Frame
variable (f : Frame R q)
include f

theorem plan : Plan R q := by
  obtain ⟨G,hw⟩ := f.diagram
  haveI : Nonempty (Vertex R q) := f.nonempty.to_subtype
  let v := fun p : ℕ → Vertex R q => fun i => (p i).val
  have hz (x y : Vertex R q) (he : G.w x y = 0) : ⟪x.val,y.val⟫ = 0 :=
    link_zero (f.ne x.property.1.1) (f.ne y.property.1.1) ((hw x y).symm.trans he)
  have hu (x y : Vertex R q) (he : G.w x y = 1) : Bond x.val y.val 1 :=
    f.single x.property.1.1 y.property.1.1 ((hw x y).symm.trans he)
  have hm (x y : Vertex R q) (t : ℕ) (ht : t ≤ 3) (e : G.Adj x y) (he : G.w x y ^ 2 = t) :
      Edge x.val y.val t :=
    f.bond x.property.1.1 y.property.1.1 (by rw [← hw];exact e) (by rwa [← hw]) ht
  have chain {n p} (h : G.Spine n p) : Chain R q n (v p) :=
    ⟨fun i _ => (p i).property,fun i j hi hj => hz _ _ (h.skip i j hi hj)⟩
  have full {n} {p : ℕ → Vertex R q} (h : Graph.Entire n p) : Exhausts R q n (v p) := by
    intro x hx
    obtain ⟨i,hi,he⟩ := h ⟨x,hx⟩
    exact ⟨i,hi,congrArg Subtype.val he⟩
  have fork {m l p b} (h : G.Fork m l p b) : Prong R q m l (v p) b.val := by
    refine ⟨⟨chain h.toSpine,fun i hi => hu _ _ (h.unit i hi)⟩,b.property,
      hu b (p m) (by rw [h.side m (by omega),if_pos rfl]),?_,?_⟩
    · intro i hi hn
      exact hz _ _ (by rw [h.side i hi,if_neg hn])
    intro x hx
    rcases h.full ⟨x,hx⟩ with e|⟨i,hi,e⟩
    · exact Or.inl (congrArg Subtype.val e)
    exact Or.inr ⟨i,hi,congrArg Subtype.val e⟩
  cases G.layout with
  | point a ha => exact .line a.val a.property fun x hx => congrArg Subtype.val (ha ⟨x,hx⟩)
  | simple h hp hf u =>
    exact .simple ⟨chain h,fun i hi => hu _ _ (u i hi)⟩ hp (full hf)
  | double h hp hf e u =>
    exact .double (chain h) hp (full hf)
      (by simpa using hm _ _ 2 (by decide) (h.step 0 hp) (by simpa using e))
      fun i hi hi' => hu _ _ (u i hi hi')
  | triple h hf e =>
    exact .triple (chain h) (full hf)
      (by simpa using hm _ _ 3 (by decide) (h.step 0 (by decide)) (by simpa using e))
  | middle h hf left e right =>
    exact .middle (chain h) (full hf) (hu _ _ left)
      (by simpa using hm _ _ 2 (by decide) (h.step 1 (by decide)) (by simpa using e)) (hu _ _ right)
  | classical h pos => exact .classical (fork h) pos
  | exceptional h lo hi => exact .exceptional (fork h) lo hi
end Frame

theorem System.classify (h : System R) : ∃ q, Frame R q ∧ Plan R q := by
  obtain ⟨q,f⟩ := h.frame
  exact ⟨q,f,f.plan⟩

end
end PolarHeat.Dynkin
