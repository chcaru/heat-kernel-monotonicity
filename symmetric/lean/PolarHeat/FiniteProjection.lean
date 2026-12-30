/-
A compact family with separated fibers of constant positive finite order projects openly.
-/
import PolarHeat.ClosedPolarRelation

open Filter Topology Set Function
open scoped Topology

namespace PolarHeat.PolarQuotient
noncomputable section

variable {E X Y I : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

def distinct (p : Y → X) := {z : Y × Y | p z.1 = p z.2 ∧ z.1 ≠ z.2}

structure Indexes (I : Type) (p : Y → X) (x : X) where
  point : I → Y
  above : ∀ i, p (point i) = x
  inj : Injective point
  hits : ∀ y, p y = x → ∃ i, point i = y

variable {x : X} {p : Y → X} {u : I → Y} {S : Set Y}

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma Indexes.complete [Finite I] (a : Indexes I p x) (he : ∀ i, p (u i) = x)
    (hi : Injective u) (y : Y) (hy : p y = x) : ∃ i, u i = y := by
  choose f hf using fun i => a.hits _ (he i)
  have hn : Injective f := fun i j e =>
    hi ((hf i).symm.trans ((congrArg a.point e).trans (hf j)))
  obtain ⟨j,hj⟩ := a.hits y hy
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective hn j
  exact ⟨i,(hf i).symm.trans hj⟩

def tuples (p : Y → X) (I : Type) (S : Set Y) :=
  {u : I → Y | (∀ i, u i ∉ S) ∧ ∀ i j, i ≠ j → (u i,u j) ∈ distinct p}

lemma closed_all {ι : Sort*} {P : Y → ι → Prop}
    (h : ∀ i, IsClosed {y | P y i}) : IsClosed {y | ∀ i, P y i} := by
  rw [setOf_forall]
  exact isClosed_iInter h

omit [TopologicalSpace X] in
lemma tuples_closed (h : IsClosed (distinct p)) (ho : IsOpen S) :
    IsClosed (tuples p I S) := by
  apply IsClosed.inter
  · exact closed_all fun i => ho.isClosed_compl.preimage (f := fun u : I → Y => u i) (continuous_apply i)
  apply closed_all
  intro i
  apply closed_all
  intro j
  exact closed_all fun _ =>
    h.preimage ((continuous_apply i).prodMk (continuous_apply j))

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma missing [Finite I] (a : ∀ x, Nonempty (Indexes I p x)) (i₀ : I) (S : Set Y) :
    (p '' S)ᶜ = (fun u => p (u i₀)) '' tuples p I S := by
  ext x
  obtain ⟨e⟩ := a x
  constructor
  · intro hx
    refine ⟨e.point,⟨fun i hi => hx ⟨_,hi,e.above i⟩,fun i j h =>
      ⟨(e.above i).trans (e.above j).symm,mt (@e.inj i j) h⟩⟩,e.above _⟩
  rintro ⟨u,⟨hu,hv⟩,h₀⟩ ⟨y,hy,he⟩
  have hh (i : I) : p (u i) = x := by
    by_cases h : i = i₀
    · subst i; exact h₀
    exact (hv i i₀ h).1.trans h₀
  obtain ⟨j,rfl⟩ := e.complete hh (fun i j h => by_contra fun he => (hv i j he).2 h) y he
  exact hu j hy

theorem projection_open [Finite I] [Nonempty I] [CompactSpace Y] [T2Space X]
    (hp : Continuous p) (h : IsClosed (distinct p)) (a : ∀ x, Nonempty (Indexes I p x)) :
    IsOpenMap p := by
  intro S hS
  rw [← isClosed_compl_iff,missing a (Classical.arbitrary I) S]
  exact ((tuples_closed h hS).isCompact.image (hp.comp (continuous_apply _))).isClosed
end
end PolarHeat.PolarQuotient
