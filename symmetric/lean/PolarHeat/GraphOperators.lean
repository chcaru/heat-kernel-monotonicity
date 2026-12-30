/-
Transfer a bounded closed relation to continuous linear maps by application to each vector.
-/
import PolarHeat.BoundedGraph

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

variable (E) in
def lift (R : F → G → Prop) (A : E →L[ℝ] F) (B : E →L[ℝ] G) := ∀ v, R (A v) (B v)

theorem lifted (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BoundedGraph (lift E R) C where
  pos := h.pos
  sub ha hb v := h.sub (ha v) (hb v)
  scale ha r v := h.scale (ha v) r
  bound := by
    intro u y hu
    refine y.opNorm_le_bound (mul_nonneg h.pos.le (norm_nonneg _)) fun v => ?_
    rw [mul_assoc]
    exact (h.bound (hu v)).trans (mul_le_mul_of_nonneg_left (u.le_opNorm v) h.pos.le)
  closed := by
    intro a b u y hr ha hb v
    exact h.closed (hr.mono fun _ hv => hv v)
      (((ContinuousLinearMap.apply ℝ F v).continuous.tendsto u).comp ha)
      (((ContinuousLinearMap.apply ℝ G v).continuous.tendsto y).comp hb)

theorem assemble {A : E →L[ℝ] F} (ha : ∀ v, ∃ y, R (A v) y) :
    ∃ B : E →L[ℝ] G, lift E R A B := by
  choose b hb using ha
  let D : E →ₗ[ℝ] G := {
    toFun := b
    map_add' := fun v w => h.unique (hb (v+w)) (by rw [map_add];exact h.add (hb v) (hb w))
    map_smul' := fun r v => h.unique (hb (r • v)) (by rw [map_smul];exact h.scale (hb v) r) }
  have hd (v : E) : ‖D v‖ ≤ C * ‖A‖ * ‖v‖ := by
    rw [mul_assoc]
    exact (h.bound (hb v)).trans (mul_le_mul_of_nonneg_left (A.le_opNorm v) h.pos.le)
  exact ⟨D.mkContinuous _ hd,hb⟩
end BoundedGraph
end
end PolarHeat.Geometry
