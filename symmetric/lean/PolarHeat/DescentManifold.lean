/-
The quotient manifold and the smoothness of the projected exponential maps.
-/
import PolarHeat.DescentOverlap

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

theorem lifted {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {g : B → X}
    (hg : Continuous g) (hb : ContDiff ℝ ∞ (fun v => q.b (g v))) :
    letI := c.atlas
    ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,T) ∞ (p ∘ g) := by
  letI := c.atlas
  intro t
  rw [contMDiffAt_iff]
  exact ⟨(c.cover.2.1.continuous.comp hg).continuousAt,
    (c.patch_at (u := c.rep (p (g t))) (g := g) (mem_chart_source T _)
      hg.continuousAt hb.contDiffAt).contDiffWithinAt⟩

omit [CompactSpace X] in
lemma motion_smooth (u : T) :
    ContDiff ℝ ∞ (fun v => q.b (q.move (M.travel u) (q.exp v))) := by
  simp only [q.action (M.travel_mem _),q.image]
  exact (M.travel u).contDiff.comp M.smooth_point

theorem shifted_smooth (u : T) :
    letI := c.atlas
    ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (fun v => p (q.move (M.travel u) (q.exp v))) :=
  c.lifted ((q.move _).continuous.comp q.exp_cont) (motion_smooth u)

theorem exp_smooth : letI := c.atlas
    ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (p ∘ q.exp) := by
  apply c.lifted q.exp_cont
  simp only [q.image]
  exact M.smooth_point

theorem manifold : letI := c.atlas
    IsManifold 𝓘(ℝ,T) ∞ Y := by
  letI := c.atlas
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ v hv
  have he : (c.patch a).symm v ∈ (c.patch b).source := hv.1.2
  rw [c.patch_inv] at he
  have hm := c.patch_at (u := b) (t := v) (g := q.move (M.travel a) ∘ q.exp) he
    ((q.move _).continuous.comp q.exp_cont).continuousAt (motion_smooth a).contDiffAt
  have hf : ⇑(c.patch a).symm = p ∘ q.move (M.travel a) ∘ q.exp := funext (c.patch_inv a)
  change ContDiffWithinAt ℝ ∞ (c.patch b ∘ (c.patch a).symm) _ _
  rw [hf]
  exact hm.contDiffWithinAt

end Descent
end Orbit
end SymmetricPair
end
end PolarHeat
