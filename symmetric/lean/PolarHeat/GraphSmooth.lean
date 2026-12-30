/-
Bounded closed graphs transfer smoothness of arbitrary finite order to a Banach target.
-/
import PolarHeat.GraphDerivative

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

omit [NormedSpace ℝ E] in
lemma continuous (hr : ∀ᶠ p in 𝓝 x, R (f p) (g p)) (hf : ContinuousAt f x) :
    ContinuousAt g x := by
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hr,hf.eventually (Metric.ball_mem_nhds _ (div_pos he h.pos))] with p hp hb
  exact (h.distance hp hr.self_of_nhds).trans_lt ((lt_div_iff₀' h.pos).mp hb)

set_option maxHeartbeats 600000 in
theorem smooth [CompleteSpace G] (ho : IsOpen s) (hr : ∀ p ∈ s, R (f p) (g p))
    {m : ℕ} (hf : ContDiffOn ℝ m f s) : ContDiffOn ℝ m g s := by
  induction m generalizing F G with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero] at hf ⊢
    exact fun p hp => (h.continuous ((eventually_mem_set.mpr (ho.mem_nhds hp)).mono hr)
      (hf.continuousAt (ho.mem_nhds hp))).continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho] at hf ⊢
    have hd (p : E) (hp : p ∈ s) :=
      h.derivative ((eventually_mem_set.mpr (ho.mem_nhds hp)).mono hr)
        (hf.1.differentiableAt (ho.mem_nhds hp)).hasFDerivAt
    exact ⟨fun p hp => (hd p hp).1.differentiableAt.differentiableWithinAt,fun h => by simp at h,
      ih (h.lifted E) (fun p hp => (hd p hp).2) hf.2.2⟩
end BoundedGraph
end
end PolarHeat.Geometry
