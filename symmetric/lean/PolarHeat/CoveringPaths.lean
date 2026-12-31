/-
Paths to any point modulo fixed-endpoint homotopy are exactly the sheets of a universal cover at that point.
-/
import Mathlib.Topology.Homotopy.Lifting

namespace PolarHeat.Riemann
noncomputable section

open Set Path.Homotopic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace Y]
    {p : Y → X} (c : IsCoveringMap p) {x z : X}

theorem path_sheets (a : p ⁻¹' {x}) :
    Function.Bijective (fun γ : Path.Homotopic.Quotient x z => c.monodromy γ a) := by
  constructor
  · intro u v h
    change c.monodromy u a = c.monodromy v a at h
    have he {b : p ⁻¹' {z}} {t : Path.Homotopic.Quotient x z}
        (e : c.monodromy t a = b) (g : Path.Homotopic.Quotient a.val b.val) :
        (g.map ⟨p,c.continuous⟩).cast a.property.symm b.property.symm = t := by
      subst b
      rw [Subsingleton.elim g (c.liftPathQuotient t a),c.map_liftPathQuotient,
        Path.Homotopic.Quotient.cast_cast]
      exact t.cast_rfl_rfl
    exact (he h (c.liftPathQuotient v a)).symm.trans (he rfl _)
  intro b
  let g := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a.val b.val)
  refine ⟨(g.map ⟨p,c.continuous⟩).cast a.property.symm b.property.symm,
    c.monodromy_eq_of_map_eq g ?_⟩
  rw [Path.Homotopic.Quotient.cast_cast]
  exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

end
end PolarHeat.Riemann
