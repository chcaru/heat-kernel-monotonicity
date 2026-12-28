/-
Invariant differentiation preserves each polynomial level and depends linearly on the velocity.
-/
import SpinCover.SpinTower

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

def First (m : ℕ) (f : Space n) :=
  ∃ D : Tangent n →ₗ[ℝ] Space n, ∀ X, HasField f X (D X) ∧ D X ∈ tower n m

def linCoeff (l : Coeff n) (X : Tangent n) : Coeff n :=
  (0,l.2.comp ((ContinuousLinearMap.mul ℝ _).flip (liftVel X)))

theorem affine_field (l : Coeff n) (X : Tangent n) :
    HasField (affine l) X (affine (linCoeff l X)) := by
  intro g s
  have h := (l.2.hasFDerivAt.comp_hasDerivAt s (move_deriv g X s)).const_add l.1
  simp only [affine_eval,linCoeff,zero_add]
  exact h

theorem lin_eval (l : Coeff n) (X : Tangent n) (g : GroupEl n) :
    affine (linCoeff l X) g = l.2 (embed g * liftVel X) := zero_add _

theorem affine_first (l : Coeff n) : First 1 (affine l) := by
  let D : Tangent n →ₗ[ℝ] Space n :=
    { toFun := fun X => affine (linCoeff l X)
      map_add' := fun X Y => ContinuousMap.ext fun g => by
        rw [ContinuousMap.add_apply,lin_eval,lin_eval,lin_eval,map_add,mul_add,map_add]
      map_smul' := fun c X => ContinuousMap.ext fun g => by
        rw [RingHom.id_apply,ContinuousMap.smul_apply,lin_eval,lin_eval,map_smul,mul_smul_comm,map_smul] }
  exact ⟨D,fun X => ⟨affine_field _ _,affine_mem _⟩⟩

theorem tower_first {m : ℕ} {f : Space n} (h : f ∈ tower n m) : First m f := by
  refine tower_induction (Q := First)
    (fun c => ⟨0,fun X => ⟨HasField.const X c,Submodule.zero_mem _⟩⟩)
    affine_first ?_ ?_ h
  · rintro m f g ⟨D,hD⟩ ⟨F,hF⟩
    exact ⟨D+F,fun X => ⟨(hD X).1.add (hF X).1,(tower n m).add_mem (hD X).2 (hF X).2⟩⟩
  rintro m f g hf hg ⟨D,hD⟩ ⟨F,hF⟩
  refine ⟨((LinearMap.mul ℝ _).flip g).comp D + (LinearMap.mul ℝ _ f).comp F,fun X => ?_⟩
  exact ⟨(hD X).1.mul (hF X).1, (tower n (m+1)).add_mem (tower_join (hD X).2 hg)
    (tower_join hf (hF X).2)⟩

theorem tower_field {m : ℕ} {f : Space n} (h : f ∈ tower n m) (X : Tangent n) :
    HasField f X (field X f) := by
  obtain ⟨D,hD⟩ := tower_first h
  rw [(hD X).1.eq]
  exact (hD X).1

theorem field_mem {m : ℕ} {f : Space n} (h : f ∈ tower n m) (X : Tangent n) :
    field X f ∈ tower n m := by
  obtain ⟨D,hD⟩ := tower_first h
  rw [(hD X).1.eq]
  exact (hD X).2
end
end HeatKernel.Spin
