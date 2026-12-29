/-
Euclidean factor of a symmetric cover. Only period images of the pole are specified.
-/
import PolarHeat.FlatCompact

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {X : Type} [MetricSpace X] {U : Type} [MetricSpace U]
    {Y : Piece R L → Type} [∀ i, MetricSpace (Y i)]
    {s t : Piece R L}


def periodsIn (L : Submodule ℤ V) (S : Submodule ℝ V) :=
  L.comap (S.subtype.restrictScalars ℤ)

instance periodsIn_discrete [DiscreteTopology L] (S : Submodule ℝ V) :
    DiscreteTopology (periodsIn L S) := by
  let f : periodsIn L S → L := fun a => ⟨a.val.val,a.property⟩
  refine DiscreteTopology.of_continuous_injective (f := f)
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) ?_
  exact fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : L => (x:V)) h))

namespace Presentation

variable (p : Presentation X U R L Y)

def origin (s : Piece R L) := p.P.e p.pole s

/-- The Euclidean coordinates of the lifted pole under the period action. -/
structure FlatLabel (s : Piece R L) where
  e : Y s ≃ᵢ s.val
  at_pole : ∀ z : s.val, z ∈ periodsIn L s.val →
    e (p.P.e (p.shift z p.pole) s) - e (p.origin s) = z

namespace FlatLabel
variable {p} (c : p.FlatLabel s)

lemma action (a : Y s) (z : s.val) (hz : z ∈ periodsIn L s.val) :
    c.e (p.act s z a) = c.e a + z := by
  have h := c.at_pole z hz
  rw [p.coordinate (show (z:V) ∈ L from hz),← origin] at h
  rw [← p.translation c.e (show (z:V) ∈ L from hz) (p.origin s) a] at h
  exact sub_eq_iff_eq_add'.mp h

lemma costs (a b : Y s) :
    p.gap s a b '' (within L s.val : Set V) =
      (fun z => dist (c.e a) (c.e b + z)^2) '' (periodsIn L s.val : Set s.val) := by
  ext t
  constructor
  · rintro ⟨z,⟨hz,hv⟩,rfl⟩
    change z ∈ s.val at hv
    refine ⟨⟨z,hv⟩,hz,?_⟩
    dsimp only
    rw [← c.action b ⟨z,hv⟩ hz,c.e.dist_eq]
    rfl
  rintro ⟨z,hz,rfl⟩
  exact ⟨z,⟨hz,z.property⟩,by dsimp only;rw [← c.action _ _ hz,c.e.dist_eq];rfl⟩

end FlatLabel
end Presentation
end
end PolarHeat.Deck
