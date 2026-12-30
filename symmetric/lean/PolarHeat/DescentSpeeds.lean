/-
Recover the smooth speed tensor in the quotient charts from the local distances.
-/
import PolarHeat.DescentManifold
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

variable {Y : Type} [MetricSpace Y] {p : X → Y} {v w : T} {y : Y}
open Set Metric Riemann

namespace Descent
variable {q} (c : q.Descent p)
open Bundle Manifold
open scoped Manifold
variable [CompactSpace X]

open Geometry

def form (v : T) : Form T :=
  (innerSL ℝ).bilinearComp (c.d.velocityMap v) (c.d.velocityMap v)

omit [CompactSpace X] in
lemma form_apply (v a b : T) : c.form v a b = ⟪c.d.velocityMap v a,c.d.velocityMap v b⟫ := rfl

omit [CompactSpace X] in
theorem form_smooth [FiniteDimensional ℝ T] : ContDiff ℝ ∞ c.form := by
  have hd := c.d.velocity_smooth
  rw [← contDiffOn_univ,contDiffOn_clm_apply]
  intro v
  rw [contDiffOn_clm_apply]
  intro w
  rw [contDiffOn_univ]
  simp only [c.form_apply]
  exact (hd.clm_apply contDiff_const).inner ℝ (hd.clm_apply contDiff_const)

include c in
theorem constant_length (u : T) {a : ℝ → T} (ha : ContinuousAt a 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ),
      dist (p (q.move (M.travel u) (q.exp (a 0)))) (p (q.move (M.travel u) (q.exp (a t)))) =
        dist (q.exp (a 0)) (q.exp (a t)) := by
  obtain ⟨r,hr,he⟩ := c.cover.uniform
  have ht : ContinuousAt (q.exp ∘ a) 0 := q.exp_cont.continuousAt.comp ha
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), dist (q.exp (a 0)) (q.exp (a t)) < r :=
    (continuousAt_const.dist ht).eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with t h
  rw [he _ _ (by rw [IsometryEquiv.dist_eq];exact h),IsometryEquiv.dist_eq]

def speeds [FiniteDimensional ℝ T] : letI := c.atlas
    SpeedAtlas T Y := by
  letI := c.atlas
  refine {
    form := fun _ => c.form
    smooth := fun _ => c.form_smooth.contDiffAt
    center := fun y => ?_
    symmetric := fun _ => Eventually.of_forall fun u v w => by
      rw [c.form_apply,c.form_apply,real_inner_comm]
    speed := fun y => Eventually.of_forall fun v a w hv ha => ?_ }
  · rw [c.center]
    ext v w
    rw [c.form_apply,c.d.velocity_zero,c.d.velocity_zero]
    rfl
  subst v
  rw [c.form_apply,real_inner_self_eq_norm_sq]
  refine (c.d.velocity_limit ha).congr' ?_
  filter_upwards [c.constant_length (c.rep y) ha.continuousAt] with t ht
  change _ = dist ((c.patch (c.rep y)).symm (a 0)) ((c.patch (c.rep y)).symm (a t))^2 / t^2
  rw [c.patch_inv,c.patch_inv,ht]

end Descent
end Orbit
end SymmetricPair
end
end PolarHeat
