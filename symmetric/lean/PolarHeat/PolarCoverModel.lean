/-
A polar quotient from closed identifications and separated, indexed fibers of a compact parameterization.
-/
import PolarHeat.SeparatedCover

open Filter Topology Set Function
open scoped Topology

namespace PolarHeat.PolarQuotient
noncomputable section

variable {E X Y I : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

structure Model (E X I : Type) [TopologicalSpace E] [TopologicalSpace X] where
  rel : Setoid E
  proj : E → X
  cont : Continuous proj
  respects : ∀ {a b}, rel a b → proj a = proj b
  closed : IsClosed {z : E × E | rel z.1 z.2}
  separated : IsClosed {z : E × E | proj z.1 = proj z.2 ∧ ¬rel z.1 z.2}
  sheets : ∀ x, ∃ u : I → E, (∀ i, proj (u i) = x) ∧
    (∀ i j, rel (u i) (u j) → i = j) ∧ (∀ a, proj a = x → ∃ i, rel (u i) a)

namespace Model
variable (m : Model E X I)

abbrev Space := Quotient m.rel
def lift : E → m.Space := Quotient.mk m.rel
def map : m.Space → X := Quotient.lift m.proj (fun _ _ h => m.respects h)

theorem map_lift (a : E) : m.map (m.lift a) = m.proj a := rfl
theorem lift_eq {a b : E} : m.lift a = m.lift b ↔ m.rel a b := Quotient.eq
theorem onto : Surjective m.lift := Quotient.mk_surjective
theorem quotient : IsQuotientMap m.lift := isQuotientMap_quotient_mk'
theorem continuous : Continuous m.map := m.quotient.continuous_iff.mpr m.cont
theorem t2 [CompactSpace E] : T2Space m.Space := hausdorff _ m.closed

theorem indexes (x : X) : Nonempty (Indexes I m.map x) := by
  obtain ⟨u,hu,hi,hs⟩ := m.sheets x
  refine ⟨fun i => m.lift (u i),hu,fun i j h => hi i j (m.lift_eq.mp h),?_⟩
  intro y hy
  obtain ⟨a,rfl⟩ := m.onto y
  obtain ⟨i,h⟩ := hs a hy
  exact ⟨i,m.lift_eq.mpr h⟩

theorem cover [CompactSpace E] [T2Space X] [Finite I] [Nonempty I] :
    IsCoveringMap m.map := by
  haveI := m.t2
  refine covering m.continuous ?_ m.indexes
  have he : distinct m.map = Prod.map m.lift m.lift ''
      {z : E × E | m.proj z.1 = m.proj z.2 ∧ ¬m.rel z.1 z.2} := by
    ext ⟨x,y⟩
    constructor
    · obtain ⟨a,rfl⟩ := m.onto x
      obtain ⟨b,rfl⟩ := m.onto y
      exact fun h => ⟨(a,b),⟨h.1,mt m.lift_eq.mpr h.2⟩,rfl⟩
    rintro ⟨⟨a,b⟩,hab,e⟩
    rw [← e]
    exact ⟨hab.1,mt m.lift_eq.mp hab.2⟩
  rw [he]
  exact (m.separated.isCompact.image
    (m.quotient.continuous.prodMap m.quotient.continuous)).isClosed

end Model
end
end PolarHeat.PolarQuotient
