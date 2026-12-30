/-
Restriction to one flat determines every function invariant under the connected pole stabilizer.
-/
import PolarHeat.ConnectedNormalizer
import PolarHeat.OrbitCharts
import PolarHeat.OrbitParameters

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

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

variable {Z : Type} {f g : X → Z}

/-- Invariance under the identity component of the pole stabilizer. -/
def RotInvariant (q : M.Orbit X) (f : X → Z) : Prop :=
  ∀ k : M.Rot, ∀ y, f (q.move k.val y) = f y

variable {q}

omit [FiniteDimensional ℝ T] in
lemma RotInvariant.pose_eq (hi : q.RotInvariant f) (k : M.Rot) (v : F) :
    f (q.pose k v) = f (q.chart F v) := hi k _

include h in
lemma RotInvariant.ext (hf : q.RotInvariant f) (hg : q.RotInvariant g)
    (he : f ∘ q.chart F = g ∘ q.chart F) : f = g := by
  funext x
  obtain ⟨k,v,rfl⟩ := q.pose_surj h x
  rw [hf.pose_eq,hg.pose_eq]
  exact congrFun he v

lemma RotInvariant.weyl (hi : q.RotInvariant f) (k : Harmonic.group (M.roots h)) (v : F) :
    f (q.chart F (k.val v)) = f (q.chart F v) := by
  obtain ⟨U,hu,he⟩ := represent_weyl h k
  rw [chart,← he v,q.natural (M.fullK.component.subset hu)]
  exact hi ⟨U,hu⟩ _

include h in
theorem rot_of_pose {p : F → Z} (he : ∀ (k : M.Rot) (v : F), f (q.pose k v) = p v) :
    q.RotInvariant f ∧ f ∘ q.chart F = p := by
  constructor
  · intro k x
    obtain ⟨l,v,rfl⟩ := q.pose_surj h x
    rw [he,pose,← q.mul (M.fullK.component.subset k.2).1 (M.fullK.component.subset l.2).1]
    exact he ⟨_,M.fullK.component.mul k.2 l.2⟩ _
  funext v
  simpa only [pose,q.move_one,Function.comp_apply, chart] using
    he ⟨1,M.fullK.component.one⟩ v
end Orbit
end SymmetricPair
end
end PolarHeat
