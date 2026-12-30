/-
The paper’s two full-period test points give fixed positive radial derivatives at late times.
-/
import PolarHeat.ExceptionalRadialValues
import PolarHeat.ExceptionalSlope

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

namespace Diagram
variable (g : Diagram r a) (h : Restricted r m a R)
include g h

variable [Finite (group R)]

variable [FiniteDimensional ℝ V] {τ : Type} {D : Spectrum V τ}

theorem radial (t : ESeries n) [DiscreteTopology (maximal t.table a)]
    [IsZLattice ℝ (maximal t.table a)] (law : Law (maximal t.table a) R D)
    {e : Ray n} (he : e.Valid t.table) (hn : e.total t.table < 0) :
    let v := e.point (weights t.table a)
    InCell (maximal t.table a) v ∧ ⟪axisVec r a t.table.θ,v⟫ = 1 ∧
    test R (axisVec r a t.table.θ) v v = 2 * e.total t.table ∧
    ∀ᶠ s in atTop, 0 < fderiv ℝ (D.profile s) v v := by
  have h₀ := e.radial g h t
  exact ⟨Ray.cell he t.certified g,Ray.high he (g.setup h t).base,h₀,
    heat_positive (g.full_term h t law) (by rw [h₀];exact mul_neg_of_pos_of_neg two_pos hn)⟩

theorem ray_rise (t : ESeries n) [DiscreteTopology (maximal t.table a)]
    [IsZLattice ℝ (maximal t.table a)] (law : Law (maximal t.table a) R D)
    {e : Ray n} (he : e.Valid t.table) (hn : e.total t.table < 0) :
    NormalRise (maximal t.table a) D.profile := by
  obtain ⟨hc,_,_,hu⟩ := g.radial h t law he hn
  exact ⟨_,0,hc,by simpa only [sub_zero] using hu⟩

end Diagram

end
end PolarHeat.Exceptional
