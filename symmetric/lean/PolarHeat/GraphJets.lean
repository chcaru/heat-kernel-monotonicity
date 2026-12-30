/-
A bounded linear graph controls every iterated derivative with the same constant.
-/
import PolarHeat.GraphSmooth

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {R : F → G → Prop} {C : ℝ} {f : E → F} {g : E → G} {x : E} {s : Set E}
    {u v : F} {y z : G}

namespace BoundedGraph
variable (h : BoundedGraph R C)
include h

set_option maxHeartbeats 600000 in
theorem jets [CompleteSpace G] (ho : IsOpen s) (hr : ∀ p ∈ s, R (f p) (g p))
    {m : ℕ} (hf : ContDiffOn ℝ m f s) (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ m g x‖ ≤ C * ‖iteratedFDeriv ℝ m f x‖ := by
  induction m generalizing F G with
  | zero =>
    rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero]
    exact h.bound (hr _ hx)
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho] at hf
    have hd (p : E) (hp : p ∈ s) :=
      h.derivative ((eventually_mem_set.mpr (ho.mem_nhds hp)).mono hr)
        (hf.1.differentiableAt (ho.mem_nhds hp)).hasFDerivAt
    rw [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv]
    exact ih (h.lifted E) (fun p hp => (hd p hp).2) hf.2.2

end BoundedGraph
end
end PolarHeat.Geometry
