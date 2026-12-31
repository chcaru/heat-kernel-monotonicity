/-
Addition descends to the quotients, with squared norms adding exactly.
-/
import PolarHeat.FlatBlockCell

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {L : Submodule ℤ V} {S : ι → Submodule ℤ V}

variable (p : Family L S)
include p

lemma Family.ident {u v : ∀ i, hull (S i)}
    (h : ∀ i, proj (group (S i)) (u i) = proj (group (S i)) (v i)) :
    proj L (∑ i, (u i : V)) = proj L (∑ i, (v i : V)) := by
  apply proj_eq.mpr
  rw [← sum_sub_distrib]
  exact L.sum_mem fun i _ => p.le i (show v i - u i ∈ group (S i) from proj_eq.mp (h i))

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

lemma Family.projected (u : ∀ i, hull (S i)) :
    ‖proj L (∑ i, (u i : V))‖^2 = ∑ i, ‖proj (group (S i)) (u i)‖^2 := by
  letI : ∀ i, DiscreteTopology (S i) := fun i => discrete_subperiod (p.le i)
  choose v hv hc using fun i => short_lift (proj (group (S i)) (u i))
  rw [← p.ident hv,cell_dist.mp (p.cell hc),p.square]
  exact sum_congr rfl fun i _ => by rw [← hv i,cell_dist.mp (hc i)]
end FlatBlocks
end
end PolarHeat
