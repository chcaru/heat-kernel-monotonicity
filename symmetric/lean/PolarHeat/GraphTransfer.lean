/-
Restrict a bounded response to a fixed data space, then subtract it from a trial value.
-/
import PolarHeat.GraphJets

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

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem transfer (A : H →L[ℝ] F) (B : H →L[ℝ] G)
    (ha : ∀ u,‖A u‖ ≤ ‖u‖) (hb : ∀ u,‖B u‖ ≤ ‖u‖) (hc : C ≤ 1) :
    BoundedGraph (fun u y => R (A u) (B u - y)) 2 := by
  refine ⟨two_pos,?_,?_,?_,?_⟩
  · intro i j a b hi hj
    simp only [map_sub,sub_sub_sub_comm (B i) (B j)]
    exact h.sub hi hj
  · intro i a hi r
    rw [map_smul,map_smul,← smul_sub]
    exact h.scale hi r
  · intro i a hi
    have ht := (h.bound hi).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hc).trans (ha _))
    rw [← sub_sub_cancel (B i) a]
    exact (norm_sub_le ..).trans (by linarith [hb i])
  intro a b u y hi hu hy
  exact h.closed hi ((A.continuous.tendsto u).comp hu)
    (((B.continuous.tendsto u).comp hu).sub hy)

omit h in
theorem function (A : F →L[ℝ] G) (hb : ∀ u,‖A u‖ ≤ ‖u‖) :
    BoundedGraph (fun u y => A u = y) 1 := by
  refine ⟨one_pos,?_,?_,?_,?_⟩
  · rintro i j _ _ rfl rfl;exact map_sub ..
  · rintro i _ rfl r;exact map_smul ..
  · rintro i _ rfl; simpa using hb i
  intro a b u y h hu hy
  exact tendsto_nhds_unique (((A.continuous.tendsto _).comp hu).congr' h) hy

end BoundedGraph
end
end PolarHeat.Geometry
