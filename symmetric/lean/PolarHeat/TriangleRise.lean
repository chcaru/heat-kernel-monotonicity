/-
A non-equilateral three-point contact forces one of its own normals to turn positive at all large times.
-/
import PolarHeat.UnbalancedContact

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

include k
theorem Canonical.triple_rise (a : Triple L q v w)
    (h : ¬(2*⟪v,w⟫ = ‖v‖^2 ∧ ‖w‖^2 = ‖v‖^2)) :
    ∃ z,Nearest L q z ∧ ∀ᶠ t in atTop, 0 < FlatLaw.slope K q (q-z) t := by
  classical
  apply k.unbalanced a.contact (B := {0,v,w}) (fun z => by simp [a.points])
  intro hz
  simp [a.first.symm,a.second.symm,a.sep] at hz
  have he (z : V) := congrArg (fun t => ⟪t,z⟫) hz
  simp only [inner_add_left,inner_zero_left] at he
  exact h (a.equilateral (by linarith [he v]) (by linarith [he w]))

theorem Canonical.acute_rise
    (hp : ∀ p, Nearest L q p ↔ p = x ∨ p = y ∨ p = z)
    (hq : q ∈ affineSpan ℝ ({x,y,z} : Set V))
    (hx : 0 < ⟪y-x,z-x⟫) (hy : 0 < ⟪x-y,z-y⟫) (hz : 0 < ⟪x-z,y-z⟫)
    (h : ¬(dist x y = dist x z ∧ dist x y = dist y z)) :
    ∃ z,Nearest L q z ∧ ∀ᶠ t in atTop, 0 < FlatLaw.slope K q (q-z) t := by
  have hu : ¬(2*⟪y-x,z-x⟫ = ‖y-x‖^2 ∧ ‖z-x‖^2 = ‖y-x‖^2) := by
    rintro ⟨h₁,h₂⟩
    apply h
    rw [dist_comm x y,dist_comm x z,dist_eq_norm,dist_eq_norm,dist_eq_norm]
    constructor
    · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₂.symm
    rw [← sub_sub_sub_cancel_right y z x]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    conv_rhs => rw [norm_sub_sq_real]
    linarith
  obtain ⟨u,hu,ht⟩ := k.triple_rise (acute_triple hp hq hx hy hz) hu
  have h₀ := ((hp x).mpr (.inl rfl)).1
  refine ⟨u+x,(Nearest.shift h₀).mp hu,?_⟩
  filter_upwards [ht,eventually_gt_atTop 0] with t hh hpos
  unfold FlatLaw.slope at hh ⊢
  rw [show q-(u+x) = q-x-u by abel]
  have he : (fun y => K t 0 (proj L y)) = (fun y => K t 0 (proj L (y-x))) := by
    ext y
    rw [show proj L (y-x) = proj L y from proj_eq.mpr (by simpa using L.neg_mem h₀)]
  rw [he]
  have ht := ((hasFDerivAt_id (𝕜 := ℝ) q).sub_const x)
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  rw [show (fun y => K t 0 (proj L (y-x))) = (fun y => K t 0 (proj L y)) ∘ (fun y => id y-x) from rfl,
    (k.fderiv hpos _ |>.comp q ht).fderiv]
  rw [(k.fderiv hpos _).fderiv] at hh
  exact hh
end
end PolarHeat
