/-
A cover by a product in grouped de Rham coordinates. Only the
images of one pole are read from period vectors. Coordinatewise
independence away from the pole is proved from symmetry.
-/
import PolarHeat.QuotientProduct
import PolarHeat.SeparateAction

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


structure Presentation (X U : Type) [MetricSpace X] [MetricSpace U]
    (R : ι → Factor V) (L : Submodule ℤ V) (Y : Piece R L → Type)
    [∀ i, MetricSpace (Y i)] where
  P : MetricProduct U Y
  project : U → X
  cover : Covering project
  above : Symmetries U
  below : Symmetries X
  component : ∀ i, Symmetries (Y i)
  pole : U
  shift : V → U → U
  continuous : ∀ z ∈ L, Continuous (shift z)
  fiber : ∀ b a, project a = project b ↔ ∃ z ∈ L, shift z b = a
  zero : shift 0 pole = pole
  label : ∀ (i : Piece R L) z w, z ∈ L → w ∈ L → Same i.val z w →
    P.e (shift z pole) i = P.e (shift w pole) i

namespace Presentation
variable (p : Presentation X U R L Y)

def place (i : Piece R L) := p.P.slice p.pole i
def act (i : Piece R L) (z : V) (y : Y i) := p.P.e (p.shift z (p.place i y)) i
def gap (i : Piece R L) (a b : Y i) (z : V) := dist a (p.act i z b)^2

lemma preserves (hz : z ∈ L) (x : U) : p.project (p.shift z x) = p.project x :=
  (p.fiber x _).mpr ⟨z,hz,rfl⟩

lemma equality (i : Piece R L) {a b : U} (he : p.P.e a i = p.P.e b i)
    (hz : z ∈ L) (hw : x ∈ L) (hs : Same i.val z x) :
    p.P.e (p.shift z a) i = p.P.e (p.shift x b) i := by
  obtain ⟨m,hm⟩ := p.P.separate p.component p.cover p.above p.below p.pole
  rw [hm _ (p.continuous _ hz) (p.preserves hz),hm _ (p.continuous _ hw) (p.preserves hw),
    p.label i _ _ hz hw hs,he]

lemma coordinate (hz : z ∈ L) (i : Piece R L) (a : U) :
    p.P.e (p.shift z a) i = p.act i z (p.P.e a i) := by
  apply p.equality _ _ hz hz (fun _ _ => rfl)
  simp [place]

lemma identity (i : Piece R L) (b : Y i) : p.act i 0 b = b := by
  obtain ⟨m,hm⟩ := p.P.separate p.component p.cover p.above p.below p.pole
  have hi := hm id continuous_id (fun _ => rfl) (p.place i b) i
  rw [act,hm _ (p.continuous _ L.zero_mem) (p.preserves L.zero_mem),p.zero]
  simpa [place] using hi.symm

lemma same (i : Piece R L) (hz : z ∈ L) (hw : x ∈ L) (hs : Same i.val z x) (b : Y i) :
    p.act i z b = p.act i x b :=
  p.equality i (a := p.place i b) rfl hz hw hs

lemma elsewhere (d : Decomposition R L) (h : s ≠ t)
    (hz : z ∈ within L s.val) (b : Y t) : p.act t z b = b := by
  rw [p.same t hz.1 L.zero_mem _ b,p.identity]
  intro v hv
  rw [inner_zero_right]
  exact d.orthogonal _ t.property _ s.property (fun he => h (Subtype.ext he.symm)) _ hv _ hz.2

end Presentation
end
end PolarHeat.Deck
