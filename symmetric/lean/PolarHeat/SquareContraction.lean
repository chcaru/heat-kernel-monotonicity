/-
Pair path homotopies to lift multiplication on the universal covering space.
-/
import PolarHeat.UniversalIsometry

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [Group X]
    {p : Y → X}

theorem simply_square [SimplyConnectedSpace Y] : SimplyConnectedSpace (Y × Y) := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance,?_⟩
  intro x y u v
  obtain ⟨s⟩ := SimplyConnectedSpace.paths_homotopic (u.map continuous_fst) (v.map continuous_fst)
  obtain ⟨t⟩ := SimplyConnectedSpace.paths_homotopic (u.map continuous_snd) (v.map continuous_snd)
  exact ⟨{
    toFun := fun z => (s z,t z)
    continuous_toFun := s.continuous.prodMk t.continuous
    map_zero_left := fun a => Prod.ext (s.apply_zero a) (t.apply_zero a)
    map_one_left := fun a => Prod.ext (s.apply_one a) (t.apply_one a)
    prop' := fun a b hb => Prod.ext (s.prop' a b hb) (t.prop' a b hb) }⟩

end
end PolarHeat.Riemann
