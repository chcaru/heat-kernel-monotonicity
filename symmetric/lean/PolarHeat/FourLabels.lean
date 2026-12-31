/-
The unweighted F4 condition lists the 24 explicit pairs of roots.
-/
import PolarHeat.GridUniformWeights
import PolarHeat.FourCoordinatesSum
import PolarHeat.AxisReading

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Grid
open Exceptional
variable {n : ℕ} {u : Fin n → V} {w α β τ : Row n} {ρ : ℝ}
    {B D S T : List (Row n)}

namespace F4
variable {v : Fin 4 → V}

def Pattern (X : Set V) (v : Fin 4 → V) := Labels X v (short ++ long)

theorem split (v : Fin 4 → V) (g : V → ℝ) :
    total v short g = Four.short (v 0) (v 1) (v 2) (v 3) g ∧
    total v long g = Four.long (v 0) (v 1) (v 2) (v 3) g := by
  have hv : ![v 0,v 1,v 2,v 3] = v := by funext i;fin_cases i <;> rfl
  exact ⟨by rw [← small,hv],by rw [← large,hv]⟩

theorem pattern {s l : ℝ} (g : ClassicalType.FFamily ρ s l v R) (h : Arrangement R) :
    Pattern (roots R) (rescale ρ ∘ v) := by
  apply labels_of_rows h g.short g.long
  intro z hz
  rw [g.rows z hz,(split _ _).1,(split _ _).2]
  rfl

theorem axes_basis (g : ClassicalType.Chart (n:=3) ρ v) :
    Basis ρ⁻¹ metric (rescale ρ ∘ v) := by
  have e := g.frame
  refine ⟨e.pos,fun i => ?_,fun _ _ => e.ortho,e.axis_ne⟩
  rw [e.norm_sq]
  fin_cases i <;> simp [metric]

end F4
end Grid
end
end PolarHeat.Dynkin
