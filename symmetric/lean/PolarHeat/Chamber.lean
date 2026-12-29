/-
A checkable positive criterion for a flat lattice, with arbitrary
(non-unit) scale. The only condition on the direction cone at a wall
is closure under orthogonal projection onto the parallel hyperplane.
-/
import PolarHeat.Projection

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

structure Chamber (L : Submodule ℤ V) where
  W : Submodule ℝ V
  F : Set (Mirror V)
  P : Set V
  finite : F.Finite
  interior : ∃ c, InteriorPoint F c
  supported : ∀ z ∈ L, z ∈ W
  normals : ∀ w ∈ F, w.n ∈ W
  allowed : ∀ w ∈ F, w.Allowed L
  cone : IsClosed P
  inside : ∀ x ∈ P, x ∈ W
  scale : ∀ x ∈ P, ∀ r : ℝ, 0 ≤ r → r • x ∈ P
  acute : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ ⟪x,y⟫
  along : ∀ x ∈ region F, x ∈ W → x ∈ P
  project : ∀ w ∈ F, ∀ x ∈ P, w.tangent x ∈ P
  size : ∃ d : ℝ, 0 < d ∧ (∀ z ∈ L, z ≠ 0 → 2 * d ≤ ‖z‖ ^ 2) ∧
    ∀ x ∈ region F, x ∈ W → ‖x‖ ^ 2 ≤ d

namespace Chamber

open Gaussian

variable {L : Submodule ℤ V} (D : Chamber L)

def K := region D.F ∩ (D.W : Set V)
def directions := D.P ∩ Metric.closedBall 0 1

lemma compact : IsCompact D.K := by
  obtain ⟨d, hd, -, hb⟩ := D.size
  refine (isCompact_closedBall (0 : V) (sqrt d)).of_isClosed_subset
    ((region_closed D.F).inter D.W.closed_of_finiteDimensional) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _), sq_sqrt hd.le]
  exact hb x hx.1 hx.2

lemma directions_compact : IsCompact D.directions :=
  (isCompact_closedBall ..).inter_left D.cone

omit [FiniteDimensional ℝ V] in
lemma unit {v : V} (hv : v ∈ D.directions) : ‖v‖ ≤ 1 := by
  simpa using (Metric.mem_closedBall.mp hv.2)

omit [FiniteDimensional ℝ V] in
lemma normalize {v : V} (hv : v ∈ D.P) : ‖v‖⁻¹ • v ∈ D.directions := by
  refine ⟨D.scale v hv _ (by positivity), ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_le_one

variable [DiscreteTopology L] {s : ℝ} {v x : V}

/-- Projection shortens any non-tangent direction. By reflection this
would not change the value of the derivative, contradicting maximality
after renormalization. -/
lemma at_wall (hs : 0 < s) (hv : v ∈ D.directions) (hp : 0 < tilted L s v x)
    (hm : ∀ p ∈ D.directions, tilted L s p x ≤ tilted L s v x)
    {w : Mirror V} (hw : w ∈ D.F) (he : ⟪w.n,x⟫ = w.cut) :
    ⟪w.n,v⟫ = 0 := by
  by_contra hn
  let u := w.tangent v
  have heq : tilted L s u x = tilted L s v x := (D.allowed w hw).tilted_tangent hs he v
  have hu : u ≠ 0 := by
    intro e
    rw [e, tilted_eq L hs, map_zero, mul_zero] at heq
    exact hp.ne heq
  have hlt : ‖u‖ < 1 := (w.tangent_drop _ hn).trans_le (D.unit hv)
  have hb := hm _ (D.normalize (D.project _ hw v hv.1))
  have ha : tilted L s (‖u‖⁻¹ • u) x = ‖u‖⁻¹ * tilted L s v x := by
    rw [← heq, tilted_eq L hs, tilted_eq L hs, map_smul, smul_eq_mul, mul_left_comm]
  exact (lt_mul_of_one_lt_left hp (one_lt_inv₀ (norm_pos_iff.mpr hu) |>.mpr hlt)).not_ge
    (ha.symm.trans_le hb)

end Chamber
end
end PolarHeat
