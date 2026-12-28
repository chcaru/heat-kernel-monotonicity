/-
Identification of the translated differential with the directional derivatives used for the Hessian.
-/
import ClassicalGroups.PolarEmbedding

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Polar
noncomputable section

open Matching FirstFoot.MetricHeat
open scoped ComplexConjugate InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {T : Anti E}


variable {F : Op E → ℝ} {f : group T → ℝ}

theorem differential_along (hf : ContDiff ℝ ∞ F) (h : ∀ P, F (rep P) = f P)
    (P : group T) (X : T.lie) :
    (embedded T).scene.diff F (rep P) X = along X.property f P := by
  have e : (fun t => f (P * ray X.property t)) =
      fun t : ℝ => F (rep P * NormedSpace.exp (t • (X:Op E))) := by
    ext t
    rw [← h,rep_mul,rep_ray]
  rw [along,e]
  exact ((embedded T).directional hf (rep P) X).deriv.symm

theorem differential_critical (hf : ContDiff ℝ ∞ F) (h : ∀ P, F (rep P) = f P)
    (P : group T) :
    (embedded T).scene.diff F (rep P) = 0 ↔ Critical f P := by
  rw [critical_iff ⟨F,hf.of_le (by simp),h⟩]
  refine ⟨fun he X hx => ?_,fun he => ContinuousLinearMap.ext fun X => ?_⟩
  · have ha := differential_along hf h P ⟨X,hx⟩
    rw [he] at ha
    exact ha.symm
  · rw [differential_along hf h,he]
    rfl

theorem differential_radical (hf : ContDiff ℝ ∞ F) (h : ∀ P, F (rep P) = f P)
    {P : group T} {X : T.lie}
    (hv : (embedded T).scene.diff ((embedded T).scene.diff F) (rep P) X = 0) :
    Radical f P X := by
  refine ⟨X.property,fun Y hy => ?_⟩
  let y : T.lie := ⟨Y,hy⟩
  let S := (embedded T).scene
  have hc : ContDiff ℝ ∞ (fun A => S.diff F A y) :=
    (S.smooth_diff hf).clm_apply contDiff_const
  have he : ∀ Q, S.diff F (rep Q) y = along hy f Q := fun Q => differential_along hf h Q y
  rw [← differential_along hc he P X,(embedded T).mixed hf,hv]
  rfl
end
end HeatKernel.ClassicalGroups.Polar
