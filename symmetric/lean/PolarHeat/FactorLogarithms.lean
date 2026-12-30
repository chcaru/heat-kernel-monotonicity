/-
Every point of a metric factor has a shortest logarithm in its own tangent subspace.
-/
import PolarHeat.BinaryOrbit
import PolarHeat.MaximalFlats
import PolarHeat.MetricTransfer

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable {D : Submodule ℝ T} {v w : T}

structure Leaf (D : Submodule ℝ T) where
  sum : M.Summand D
  radial : Radial q D
  d : q.Normal

theorem exp_bound [FiniteDimensional ℝ T] (v : T) : dist q.o (q.exp v) ≤ ‖v‖ := by
  obtain ⟨F,hv,hf⟩ := M.flat_through v
  obtain ⟨z,hz,he⟩ := (q.flats hf).nearest (q.chart_base F) ⟨v,hv⟩
  exact le_trans he.le (by simpa using hz.2 0 (Submodule.zero_mem _))

theorem exp_cont [CompactSpace X] : Continuous q.exp := by
  apply (q.continuous.isClosedEmbedding q.inj).isInducing.continuous_iff.mpr
  rw [show q.b ∘ q.exp = M.point from funext q.image]
  exact M.smooth_point.continuous

open Submodule

namespace Leaf
variable {q} [FiniteDimensional ℝ T] (l : q.Leaf D)

include l in
theorem shortest (x : q.piece D) : ∃ v ∈ D, q.exp v = x ∧ ‖v‖ = dist q.o x := by
  obtain ⟨a,ha,he⟩ := q.shortest x
  have hi := x.property
  obtain ⟨b,hb,hx⟩ := hi
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (show a ∈ D ⊔ Dᗮ from by
    rw [sup_orthogonal_of_hasOrthogonalProjection]; trivial)
  have ht := l.sum.pythagoras q l.radial hv hw hb (Dᗮ.zero_mem)
  rw [ha,add_zero,hx,dist_self,q.zero] at ht
  have eq := dist_eq_zero.mp (show dist (q.exp v) x = 0 by
    nlinarith [sq_nonneg (dist (q.exp w) q.o)])
  have hh := q.exp_bound v
  rw [eq] at hh
  refine ⟨v,hv,eq,le_antisymm ?_ hh⟩
  rw [← he,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_add_sq_real,hw _ hv]
  nlinarith [sq_nonneg ‖w‖]

end Leaf
end Orbit
end SymmetricPair
end
end PolarHeat
