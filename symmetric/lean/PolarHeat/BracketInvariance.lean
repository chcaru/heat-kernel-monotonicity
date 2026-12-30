/-
Infinitesimal commutators suffice for invariance under the identity component of the isometry stabilizer.
-/
import PolarHeat.IsotropyOfFunction
import PolarHeat.PolarDescent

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

open Set
variable [CompactSpace X] {Z : Type} [TopologicalSpace Z] [T2Space Z] {f : X → Z}

variable [FiniteDimensional ℝ T] (hf : Continuous f)
    (hb : ∀ v w, ⁅M.P v,M.P w⁆ ∈ (q.preserve hf).generators)
include hb

theorem bracket_weyl (g : Harmonic.group (M.roots h)) (v : F) :
    f (q.chart F (g.val v)) = f (q.chart F v) := by
  refine Harmonic.group.generate (R := M.roots h) (T := g.val)
    (P := fun U => f (q.chart F (U v)) = f (q.chart F v)) rfl ?_ g.property
  intro i U _ he
  obtain ⟨z,hz,hn⟩ := M.unit_root i
  have hu : M.halfTurn h i z ∈ (q.preserve hf).carrier := hb _ _ _
  have hm := M.reflects h i hz hn (U v)
  rw [← M.mirror_weight h i] at hm
  change f (q.exp (Harmonic.reflect (M.roots h i).a (U v):T)) = _
  rw [Harmonic.reflect,← hm,q.natural hu.1,hu.2]
  exact he

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

include h in
theorem bracket_invariant : q.RotInvariant f := by
  suffices hi : ∀ (k : M.Rot) (v : F), f (q.pose k v) = (f ∘ q.chart F) v from
    (rot_of_pose h hi).1
  intro k v
  let G := q.preserve hf
  obtain ⟨a,ha,he⟩ := M.regular h
  obtain ⟨U,hu,hh⟩ := G.component.align a (M.action k.val v)
    (fun W hw => G.path (hb _ _))
  have hU : U ∈ M.fullK.component.carrier := connectedComponentIn_mono 1 G.subset hu
  have hn := (he _).mp hh
  let w : F := ⟨_,hn⟩
  have hj : q.pose ⟨1,M.fullK.component.one⟩ w =
      q.pose ⟨U * k.val,M.fullK.component.mul hU k.2⟩ v := by
    rw [pose,q.move_one,pose,← q.natural (M.fullK.component.subset
      (M.fullK.component.mul hU k.2)),M.fullK.component.act_mul hU k.2]
  obtain ⟨g,hg⟩ := q.pose_relation h hj
  have hx : q.chart F (g.val v) = q.chart F w :=
    q.inj (by rw [chart,chart,q.image,q.image]; exact (M.period_diff h _ _).mp hg)
  rw [pose,q.move_one,pose,q.mul (M.fullK.component.subset hU).1
    (M.fullK.component.subset k.2).1] at hj
  have hy := congrArg f hj.symm
  rw [(G.sub hu).2] at hy
  exact hy.trans ((congrArg f hx.symm).trans (q.bracket_weyl h hf hb g v))
end Orbit
end SymmetricPair
end
end PolarHeat
