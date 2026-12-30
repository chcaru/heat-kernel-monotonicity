/-
The E₆ and E₇ minima and the crossing lengths.
-/
import PolarHeat.ExceptionalCutRow
import PolarHeat.DiagramMass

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

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

omit [Fintype ι] in
theorem Diagram.cut_six {a : Fin 6 → V} (d : Diagram r a) (g : Restricted r m a R)
    (he : L = maximal E6 a) : CutRow R L (lattice a) (r*4/3) r := by
  have h := d.cut_row g certified6 he (by decide) (by decide)
  change CutRow R L (lattice a) (r * ((4:ℤ):ℝ) / ((3:ℤ):ℝ)) r at h
  norm_num at h
  exact h

omit [Fintype ι] in
theorem Diagram.cut_seven {a : Fin 7 → V} (d : Diagram r a) (g : Restricted r m a R)
    (he : L = maximal E7 a) : CutRow R L (lattice a) (r*3/2) r := by
  have h := d.cut_row g certified7 he (by decide) (by decide)
  change CutRow R L (lattice a) (r * ((3:ℤ):ℝ) / ((2:ℤ):ℝ)) r at h
  norm_num at h
  exact h

end
end PolarHeat.Exceptional
