/-
Exactly three active sheets, all with unique shortest representatives.
-/
import PolarHeat.CyclicThirdTie
import PolarHeat.CyclicTriangleObstruction
import PolarHeat.CyclicCutRow

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

variable [FiniteDimensional ℝ V] [DiscreteTopology (weights e)]

lemma Frame.triangle_location [DecidableEq V] (h : Frame r e) (hij : i ≠ j) :
    Location (weights e) (coroots e) (triangle e i j) {0,e i,e i+e j} := by
  apply (h.weight_triple hij).location (h.no_one i) (h.no_two hij)
  rw [show e i-(e i+e j) = -e j by abel,Submodule.neg_mem_iff]
  exact h.no_one j

lemma Frame.active_single (h : Frame r e) (hij : i ≠ j)
    (hz : Nearest (weights e) (triangle e i j) z) :
    InCell (coroots e) (triangle e i j - z) ∧ Single (coroots e) (triangle e i j - z) := by
  classical
  have l := h.triangle_location hij
  refine single_at_nearest hz ?_ (fun y hy => l.different z ((l.points z).mpr hz)
    y ((l.points y).mpr hy))
  apply Submodule.span_le.mpr
  rintro _ ⟨u,v,rfl⟩
  exact (weights e).sub_mem (weight _ _) (weight _ _)

end
end PolarHeat.TypeA
