/-
Deck maps in one factor commute with transvections and have constant displacement.
-/
import PolarHeat.DescendedProduct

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

namespace Presentation
variable (p : Presentation X U R L Y) (d : Decomposition R L)


lemma transvection (hz : z ∈ L) (s : Piece R L) (o m a : Y s) :
    p.act s z ((p.component s).flip m ((p.component s).flip o a)) =
    (p.component s).flip m ((p.component s).flip o (p.act s z a)) := by
  have h := congrArg (fun u => p.P.e u s) (p.cover.commute p.above p.below
    (p.continuous _ hz) (p.preserves hz) (p.place s o) (p.place s m) (p.place s a))
  simpa only [p.coordinate hz,p.P.symmetry p.component p.cover.upstairs,place,
    p.P.coordinate] using h

lemma transport (hz : z ∈ L) (s : Piece R L) (a b : Y s) :
    ∃ T : Y s → Y s, Isometry T ∧ T a = b ∧ T (p.act s z a) = p.act s z b ∧
      ∃ m, T = (p.component s).flip m ∘ (p.component s).flip a := by
  obtain ⟨g,hg,h₀,h₁⟩ := p.P.coordinate_joined p.pole p.cover.upstairs s a b
  let m := g (1/2)
  let T := (p.component s).flip m ∘ (p.component s).flip a
  have he : T a = b := by
    rw [show T a = _ from Function.comp_apply ..,Symmetries.center,← h₀,
      (p.component s).midpoint hg,h₁]
  refine ⟨T,((p.component s).isometry _).comp ((p.component s).isometry _),he,
    ?_,m,rfl⟩
  exact (p.transvection hz s a m a).symm.trans (congrArg (p.act s z) he)

theorem displacement (hz : z ∈ L) (s : Piece R L) (a b : Y s) :
    dist b (p.act s z b) = dist a (p.act s z a) := by
  obtain ⟨T,hT,ha,hb,-⟩ := p.transport hz s a b
  exact (congrArg₂ dist ha hb).symm.trans (hT.dist_eq ..)


end Presentation
end
end PolarHeat.Deck
