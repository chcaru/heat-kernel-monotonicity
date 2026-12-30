/-
Identify the integral complement with the periods in the real orthogonal complement.
-/
import PolarHeat.ShortestSummand

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

omit [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L] in
theorem orthPeriods_real (L : Submodule ℤ V) (A : Set V) :
    orthPeriods L (Submodule.span ℤ A) = L ⊓ (Submodule.span ℝ A)ᗮ.restrictScalars ℤ := by
  ext v
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    change v ∈ (Submodule.span ℝ A)ᗮ
    apply (Submodule.mem_orthogonal ..).mpr
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => exact h.2 _ (Submodule.subset_span hx)
    | zero => simp
    | add x y _ _ ih iy => rw [inner_add_left,ih,iy,add_zero]
    | smul c x _ ih => rw [real_inner_smul_left,ih,mul_zero]
  intro h
  exact ⟨h.1,fun _ hu => span_ortho
    (fun _ hw => Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hw)
      (show v ∈ (Submodule.span ℝ A)ᗮ from h.2)) hu⟩

include k in
theorem Canonical.shortest (h : {t | Riemann.Good K t}.Infinite) (m : Minimum L r) :
    let S := Roots L r
    Split L (Submodule.span ℤ S) (L ⊓ (Submodule.span ℝ S)ᗮ.restrictScalars ℤ) ∧
    ADE.SumAt r (Submodule.span ℤ S) ∧
    ∀ x ∈ S,(∀ y ∈ S,Harmonic.reflect x y ∈ S) ∧
      (∀ y ∈ S,∃ n : ℤ,2*⟪x,y⟫ / ‖x‖^2 = n) ∧ (∀ z ∈ L,Harmonic.reflect x z ∈ L) := by
  have a := k.triangle h
  exact ⟨by rw [← orthPeriods_real];exact m.split a,m.sum_at a,fun _ hx =>
    ⟨fun _ hy => m.reflected a hx hy,fun _ hy => m.root_integer a hx hy,fun _ hz => m.preserves a hx hz⟩⟩
end
end PolarHeat
