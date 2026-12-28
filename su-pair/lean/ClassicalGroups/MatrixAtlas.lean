/-
The atlas of right exponential steps in a compact matrix group and its conjugation symmetry.
-/
import ClassicalGroups.ConjugationAction

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set


variable {G : Type} [Group G] [TopologicalSpace G]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {L : Submodule ℝ A}

open FirstFoot.MetricHeat

namespace MatrixData

variable (D : MatrixData G L)

theorem exp_patch :
    ∀ x ∈ range D.rep, ∃ u : A → L, u x = 0 ∧ ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ u y ∧ (y ∈ range D.rep → x * NormedSpace.exp (u y : A) = y) := by
  rintro _ ⟨g,rfl⟩
  let u := fun X => retract L (logarithm (D.rep g⁻¹ * X))
  have ht := (continuous_const (y := D.rep g⁻¹) |>.mul continuous_id).tendsto (D.rep g)
  change Tendsto (fun Y => D.rep g⁻¹ * Y) _ (𝓝 (D.rep g⁻¹ * D.rep g)) at ht
  rw [D.left] at ht
  refine ⟨u,by simp [u,FirstFoot.MetricHeat.log_one],?_⟩
  filter_upwards [ht.eventually D.near_one] with y hy
  refine ⟨(retract L).contDiff.contDiffAt.comp y
    (hy.1.comp y (contDiffAt_const.mul contDiffAt_id)),?_⟩
  rintro ⟨h,rfl⟩
  have hL := hy.2.2 ⟨g⁻¹*h,D.mul _ _⟩
  unfold u
  rw [retract_mem _ hL,hy.2.1,← mul_assoc,D.right,one_mul]

omit [FiniteDimensional ℝ A] in
theorem stay (x : A) (X : L) :
    x * NormedSpace.exp (X : A) ∈ range D.rep ↔ x ∈ range D.rep := by
  obtain ⟨g,hg⟩ := D.exp _ X.property
  rw [← hg]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y*g⁻¹,by rw [D.mul,hy,mul_assoc,D.right,mul_one]⟩
  rintro ⟨y,rfl⟩
  exact ⟨y*g,D.mul _ _⟩

variable [IsTopologicalGroup G] [CompactSpace G]

def scene : Scene G A L where
  K := range D.rep
  compact := isCompact_range D.cont
  move x X := x * NormedSpace.exp (X:A)
  smooth := contDiff_fst.mul (exp_smooth.comp (L.subtypeL.contDiff.comp contDiff_snd))
  zero x := by simp
  stay := D.stay
  chart := D.exp_patch
  a := D.action
  b := D.adjoint
  mem := fun g _ => D.conj_mem g
  equiv g x v _ := by
    change D.conjugate g x * NormedSpace.exp (D.induced g v : A) =
      D.conjugate g (x * NormedSpace.exp (v:A))
    rw [D.induced_val,D.conj_exp]
    simp only [conj_explicit,mul_assoc]
    rw [← mul_assoc (D.rep g⁻¹),D.left,one_mul]

end MatrixData
end
end HeatKernel.ClassicalGroups.Matching
