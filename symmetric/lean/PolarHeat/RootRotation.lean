/-
An explicit continuous path of isometries fixes the pole and the remote wall and ends in a Weyl reflection.
-/
import PolarHeat.RootReflection
import PolarHeat.RootWall
import PolarHeat.MaximalFlats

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

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

open Real Deck

variable [FiniteDimensional ℝ T] [CompactSpace X]

theorem rotation (i : M.Root F) :
    Rotation (q.chart F) (axis (M.roots h) i) q.o := by
  obtain ⟨z,hz,hn⟩ := M.unit_root i
  let c := π / ‖M.weight h i‖
  let A := M.rotationGen h i z
  let U := fun t : ℝ => flow A (t*c)
  have hm (t) : U t ∈ M.K := M.K_path (M.rotation_mem h i z) (t*c)
  have hu : Continuous U := by
    unfold U flow
    exact MatrixFlow.smooth.continuous.comp (show Continuous (fun t : ℝ => (t*c) • A) by fun_prop)
  refine ⟨fun t => q.move (U t),?_,fun t => (q.move (U t)).isometry,?_,?_,?_,?_⟩
  · intro x
    apply (q.continuous.isClosedEmbedding q.inj).isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def,q.action (hm _).1]
    fun_prop
  · intro x
    dsimp only
    rw [show U 0 = 1 by simp [U],q.move_one]
  · intro t
    apply q.inj
    rw [q.action (hm t).1,q.center,(hm t).2]
  · intro t v hv
    apply q.inj
    rw [q.action (hm t).1,chart,q.image]
    exact M.fixes_wall h i hz v hv (t*c)
  intro v
  dsimp only
  rw [chart,chart,← q.natural (hm 1),M.mirror_axis]
  rw [show U 1 = M.halfTurn h i z by simp [U,A,c,halfTurn],M.reflects h i hz hn]

end Orbit
end SymmetricPair
end
end PolarHeat
