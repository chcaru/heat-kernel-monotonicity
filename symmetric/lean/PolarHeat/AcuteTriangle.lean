/-
Form the exact three-point contact from three acute angles and the affine plane condition.
-/
import PolarHeat.AcuteWeights

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

omit [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem acute_triple
    (hp : ∀ p, Nearest L q p ↔ p = x ∨ p = y ∨ p = z)
    (hq : q ∈ affineSpan ℝ ({x,y,z} : Set V))
    (hx : 0 < ⟪y-x,z-x⟫) (hy : 0 < ⟪x-y,z-y⟫) (hz : 0 < ⟪x-z,y-z⟫) :
    Triple L (q-x) (y-x) (z-x) := by
  have h := (hp x).mpr (.inl rfl)
  have points (p : V) : Nearest L (q-x) p ↔ p = 0 ∨ p = y-x ∨ p = z-x := by
    rw [Nearest.shift h.1,hp,eq_sub_iff_add_eq,eq_sub_iff_add_eq]
    simp
  have hv := (points _).mpr (Or.inr (Or.inl rfl))
  have hw := (points _).mpr (Or.inr (Or.inr rfl))
  refine ⟨fun he => by simp [he] at hx,fun he => by simp [he] at hx,
    fun he => by simp [sub_left_inj.mp he] at hy,points,?_⟩
  have h₁ := (h.translate.nearest_iff hv.1).mp hv
  have h₂ := (h.translate.nearest_iff hw.1).mp hw
  obtain ⟨a,b,he⟩ := in_plane hq
  rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_comm (y-x)] at h₁
  rw [he,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h₂
  rw [← neg_sub y,show z-y = z-x-(y-x) by abel,inner_neg_left,inner_sub_right,
    real_inner_self_eq_norm_sq] at hy
  rw [← neg_sub z,show y-z = y-x-(z-x) by abel,inner_neg_left,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm (y-x)] at hz
  obtain ⟨_,_,ha,hb,hab⟩ := acute_formula hx (by linarith) (by linarith) h₁ h₂
  exact ⟨a,b,ha,hb,hab,he⟩
end
end PolarHeat
