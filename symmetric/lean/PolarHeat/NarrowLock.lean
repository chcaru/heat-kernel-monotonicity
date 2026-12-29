/-
On a locked block there are exactly two positive restricted roots.
The rotated square basis has the asserted period lattice.
-/
import PolarHeat.RootRestriction
import PolarHeat.DiagonalPair

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {S : Submodule ℝ V} {a b : Members R S}

omit [Fintype ι]


lemma Lock.narrow (h : Lock R L a.1 b.1) :
    Lock (rootsIn R S) (periodsIn L S) a b where
  ne e := h.ne (congrArg (fun k : Members R S => k.1) e)
  left k hk := h.left k.1 (fun e => hk (Subtype.ext e))
  right k hk := h.right k.1 (fun e => hk (Subtype.ext e))
  length := h.length
  multiplicity := h.multiplicity
  flip := h.flip
  missing := h.missing

lemma Lock.members (h : Lock R L a.1 b.1) (p : Periods R L Q)
    (e : S = block R a.1 ⊔ block R b.1) (k : Members R S) :
    k = a ∨ k = b := by
  by_contra! hn
  have he : (R k.1).a ∈ block R a.1 ⊔ block R b.1 := e ▸ k.2
  have hj := h.parts p he
  rw [part,part,h.left k.1 (fun e => hn.1 (Subtype.ext e)),
    h.right k.1 (fun e => hn.2 (Subtype.ext e)),zero_smul,zero_smul,add_zero] at hj
  exact p.nz _ hj

lemma Lock.spans (h : Lock R L a.1 b.1) (p : Periods R L Q)
    (e : S = block R a.1 ⊔ block R b.1) :
    space ![axis (rootsIn R S) a,axis (rootsIn R S) b] = ⊤ := by
  let W := space ![axis (rootsIn R S) a,axis (rootsIn R S) b]
  have hu : axis (rootsIn R S) a ∈ W := space_mem _ 0
  have hv : axis (rootsIn R S) b ∈ W := space_mem _ 1
  apply top_unique
  intro x _
  have he : (x:V) ∈ block R a.1 ⊔ block R b.1 := e ▸ x.property
  convert! W.add_mem (W.smul_mem ⟪(R a.1).a,x.val⟫ hu)
    (W.smul_mem ⟪(R b.1).a,x.val⟫ hv) using 1
  exact Subtype.ext (h.parts p he)


theorem narrow_diagonal (h : within L S = diagonal R a.1 b.1) :
    periodsIn L S = diagonal (rootsIn R S) a b := by
  ext x
  have he : x ∈ periodsIn L S ↔ x.val ∈ within L S :=
    ⟨fun hx => ⟨hx,x.property⟩,fun hx => hx.1⟩
  rw [he,h,diagonal,diagonal,Submodule.mem_span_pair,Submodule.mem_span_pair]
  exact ⟨fun ⟨m,n,he⟩ => ⟨m,n,Subtype.ext he⟩,
    fun ⟨m,n,he⟩ => ⟨m,n,congrArg S.subtype he⟩⟩

theorem Lock.order [Fintype ι] (h : Lock R L i j) (q : CentralForm R L)
    (e : S = block R i ⊔ block R j) (w : within L S = diagonal R i j) :
    PositiveForm (rootsIn R S) (periodsIn L S) := by
  let a : Members R S := ⟨i,by rw [e]; exact Submodule.mem_sup_left (linked.refl R i).mem⟩
  let b : Members R S := ⟨j,by rw [e]; exact Submodule.mem_sup_right (linked.refl R j).mem⟩
  have hab : Lock R L a.1 b.1 := h
  rw [narrow_diagonal (a := a) (b := b) w]
  exact positive_lock hab.narrow (central_restrict q S).periods (hab.members q.periods e)
    (hab.spans q.periods e)
end
end PolarHeat.Deck
