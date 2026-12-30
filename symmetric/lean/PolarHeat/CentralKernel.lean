/-
Recover an arbitrary symmetric covering as a quotient by central translations.
-/
import PolarHeat.CentralFibers

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}
    {a : V → X} {σ : X → X ≃ᵢ X}

namespace CentralAction
variable (d : CentralAction Q Λ a σ) {x y : X} {z w : V}
    {Y : Type} {p : X → Y} {L : Submodule ℤ V}

/-- Lattice of translations acting trivially after projection. -/
def kernel (p : X → Y) : Submodule ℤ V :=
  AddSubgroup.toIntSubmodule {
    carrier := {z | z ∈ coweights Q ∧ ∀ x, p (d.move z x) = p x}
    zero_mem' := ⟨Submodule.zero_mem _,fun x => by rw [d.zero]⟩
    add_mem' := by
      rintro z w ⟨hz,he⟩ ⟨hw,hf⟩
      exact ⟨Submodule.add_mem _ hz hw,fun x => by rw [← d.add _ hz _ hw,he,hf]⟩
    neg_mem' := by
      rintro z ⟨hz,he⟩
      refine ⟨Submodule.neg_mem _ hz,fun x => ?_⟩
      have hm := he (d.move (-z) x)
      rwa [d.add _ hz _ (Submodule.neg_mem _ hz),add_neg_cancel,d.zero,eq_comm] at hm }

lemma lower (p : X → Y) : Λ ≤ d.kernel p := by
  intro z hz
  have h := included d.central hz
  exact ⟨h,fun x => congrArg p ((d.stabilizes h x).mpr hz)⟩

lemma upper (p : X → Y) : d.kernel p ≤ coweights Q := fun _ h => h.1

/-- The quotient map has exactly the orbits of this intermediate lattice as fibers. -/
def Fibers (L : Submodule ℤ V) (p : X → Y) :=
  ∀ x y, p y = p x ↔ ∃ z ∈ L, d.move z x = y

variable (tr : ∀ x y, ∃ e ∈ transvections σ, e x = y)
include tr

lemma of_pole (h : PreservesFibers p σ) (hz : z ∈ coweights Q)
    (he : p (a z) = p (a 0)) : z ∈ d.kernel p := by
  refine ⟨hz,fun x => ?_⟩
  obtain ⟨e,he',rfl⟩ := tr (a 0) x
  rw [← d.commutes hz he',d.translates hz]
  exact (h.action he' _ _).mpr he

theorem all_fibers [MetricSpace Y] (h : PreservesFibers p σ) (c : Covering p) :
    d.Fibers (d.kernel p) p := by
  intro x y
  constructor
  · intro he
    obtain ⟨g,hg,rfl⟩ := tr (a 0) x
    obtain ⟨u,rfl⟩ := g.surjective y
    have hf := (h.action hg _ _).mp he
    obtain ⟨z,hz,rfl⟩ := d.fixed _ (h.fiber_fixed c hf)
    exact ⟨z,d.of_pole tr h hz hf,by rw [← d.commutes hz hg,d.translates hz]⟩
  rintro ⟨z,hz,rfl⟩
  exact hz.2 _

omit tr in
theorem recovers (lo : Λ ≤ L) (hi : L ≤ coweights Q) (hf : d.Fibers L p)
    (ha : ∀ z w, a z = a w ↔ z-w ∈ Λ) (z : V) : p (a z) = p (a 0) ↔ z ∈ L := by
  rw [hf]
  constructor
  · rintro ⟨w,hw,he⟩
    rw [d.translates (hi hw)] at he
    have hm := lo ((ha w z).mp he)
    simpa using L.sub_mem hw hm
  exact fun hz => ⟨z,hz,d.translates (hi hz)⟩

end CentralAction
end
end PolarHeat.Riemann
