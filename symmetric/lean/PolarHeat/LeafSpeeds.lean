/-
Recover the metric tensor on the factor from the ambient expression for the speed.
-/
import PolarHeat.LeafManifold
import PolarHeat.OrbitMetricSpeed
import PolarHeat.AtlasDistance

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

open Submodule

namespace Leaf
variable {q} [FiniteDimensional ℝ T] (l : q.Leaf D)

open Bundle Manifold
open scoped Manifold

variable [CompactSpace X]

open Geometry Riemann

def form (v : D) : Form D :=
  let A := (l.d.velocityMap v).comp D.subtypeL
  (innerSL ℝ).bilinearComp A A

omit [CompactSpace X] [FiniteDimensional ℝ T] in
theorem form_apply (v a b : D) : l.form v a b =
    ⟪l.d.velocityMap v a,l.d.velocityMap v b⟫ := rfl

omit [CompactSpace X] in
theorem form_smooth : ContDiff ℝ ∞ l.form := by
  have hd := l.d.velocity_smooth.comp D.subtypeL.contDiff
  rw [← contDiffOn_univ,contDiffOn_clm_apply]
  intro v
  rw [contDiffOn_clm_apply]
  intro w
  rw [contDiffOn_univ]
  simp only [l.form_apply]
  exact (hd.clm_apply contDiff_const).inner ℝ (hd.clm_apply contDiff_const)

def speeds : letI := l.atlas
    SpeedAtlas D (q.piece D) := by
  letI := l.atlas
  refine {
    form := fun _ => l.form
    smooth := fun _ => l.form_smooth.contDiffAt
    center := fun x => ?_
    symmetric := fun _ => Eventually.of_forall fun u v w => by
      rw [l.form_apply,l.form_apply,real_inner_comm]
    speed := fun x => Eventually.of_forall fun u c v hc hd => ?_ }
  · rw [l.center]
    ext v w
    rw [l.form_apply,Submodule.coe_zero,l.d.velocity_zero,l.d.velocity_zero]
    rfl
  change Tendsto (fun t =>
    dist (l.transport (represent x) (q.param D u))
      (l.transport (represent x) (q.param D (c t)))^2 / t^2) _ _
  simp only [IsometryEquiv.dist_eq, l.form_apply,real_inner_self_eq_norm_sq]
  subst u
  change Tendsto (fun t => dist (q.exp (c 0)) (q.exp (c t)) ^ 2 / t ^ 2)
    (𝓝[≠] 0) (𝓝 (‖l.d.velocityMap (c 0) v‖^2))
  exact l.d.velocity_limit (a := fun t => (c t : T)) (w := (v:T))
    (D.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hd)

end Leaf
end Orbit
end SymmetricPair
end
end PolarHeat
