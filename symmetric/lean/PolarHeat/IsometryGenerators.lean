/-
The one-parameter isometry generators form a real subspace and include every tangent to an isometry arc.
-/
import PolarHeat.CompactMatrices
import PolarHeat.ExponentialFlow

open Filter Manifold
open scoped RealInnerProductSpace Topology Manifold ContDiff

namespace PolarHeat.Representation.Full
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type} [MetricSpace X] {b : X → H}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (h : Full E b)

open MatrixFlow
variable [FiniteDimensional ℝ H] [CompactSpace X]
    {A B : H →L[ℝ] H}

theorem generated {c : ℝ → H →L[ℝ] H} (hc : c 0 = 1)
    (hd : HasDerivAt c A 0) (hg : ∀ t, c t ∈ h.group) (t : ℝ) : flow A t ∈ h.group := by
  have hf : HasDerivAt (fun s : ℝ => c (t*s)) (t • A) 0 := by
    have hy := hd.scomp_of_eq (0 : ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul t) (mul_zero t).symm
    simpa [Function.comp_def] using hy
  exact h.closed.mem_of_tendsto (euler (by simpa using hc) hf)
    (Eventually.of_forall (fun n => h.pow_mem (hg _) n))

def algebra : Submodule ℝ (H →L[ℝ] H) where
  carrier := {A | ∀ t, flow A t ∈ h.group}
  add_mem' := by
    intro A B ha hb
    have hd : HasDerivAt (flow A * flow B) (A+B) 0 := by
      simpa using (init A).mul (init B)
    exact h.generated (by simp) hd (fun t => h.mul_mem (ha t) (hb t))
  zero_mem' := by
    intro t
    simpa [flow] using h.one_mem
  smul_mem' := by
    intro s A ha t
    rw [scale]
    exact ha _

theorem member (ha : A ∈ h.algebra) (t : ℝ) : flow A t ∈ h.group := ha t

theorem arc {c : ℝ → H →L[ℝ] H} (hc : c 0 = 1)
    (hd : HasDerivAt c A 0) (hg : ∀ t, c t ∈ h.group) : A ∈ h.algebra :=
  h.generated hc hd hg

end
end PolarHeat.Representation.Full
