/-
Reversals in the quotient charts yield the intrinsic symmetric manifold structure.
-/
import PolarHeat.DescentDistance
import PolarHeat.IsometrySmooth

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

lemma at_origin (y : Y) :
    letI := c.atlas
    ∃ s : Y ≃ᵢ Y, s y = y ∧ Function.Involutive s ∧
      (chartAt T y ∘ s ∘ (chartAt T y).symm) =ᶠ[𝓝 (0:T)] (fun v => -v) := by
  letI := c.atlas
  let a := c.rep y
  obtain ⟨s,hs,ht,he⟩ := c.reversal a
  rw [q.shift_pole,c.represents] at hs
  refine ⟨s,hs,ht,?_⟩
  have hh : (0:T) ∈ (c.patch a).target := by
    have h := (chartAt T y).map_source (mem_chart_source T y)
    rw [c.center] at h
    exact h
  filter_upwards [(continuous_neg.continuousAt (x := (0:T))).eventually
    ((c.patch a).open_target.mem_nhds (by simpa using hh : -(0:T) ∈ (c.patch a).target))] with v hv
  change c.patch a (s ((c.patch a).symm v)) = -v
  rw [c.patch_inv,he,← c.patch_inv]
  exact (c.patch a).right_inv hv

variable [FiniteDimensional ℝ T] [ConnectedSpace X]

theorem symmetric :
    letI := c.atlas
    letI := c.manifold
    letI := c.speeds.tensor
    Symmetric T Y := by
  letI := c.atlas
  letI := c.manifold
  letI := c.speeds.tensor
  haveI := c.speeds.smooth_tensor
  haveI := c.intrinsic
  haveI := c.cover.1.compactSpace c.cover.2.1.continuous
  haveI := c.cover.1.connectedSpace c.cover.2.1.continuous
  refine ⟨inferInstance,inferInstance,inferInstance,c.speeds.smooth_tensor,
    c.speeds.continuous_tensor,c.intrinsic,fun y => ?_⟩
  obtain ⟨s,hs,hf,hn⟩ := c.at_origin y
  have he : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ s := isometry_smooth s
  refine ⟨s,hs,hf,he,fun v => ?_⟩
  rw [mfderiv,if_pos ((he y).mdifferentiableAt (by simp)),
    modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  change fderiv ℝ (chartAt T (s y) ∘ s ∘ (chartAt T y).symm) (chartAt T y y) v = _
  rw [hs,c.center,hn.fderiv_eq,show fderiv ℝ (fun v : T => -v) 0 =
    -(ContinuousLinearMap.id ℝ _) from (hasFDerivAt_id _).neg.fderiv]
  rfl

end Descent
end Orbit
end SymmetricPair
end
end PolarHeat
