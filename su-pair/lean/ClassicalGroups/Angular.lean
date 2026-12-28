/-
Physical angles and the radial differential operator. The density J is
unnormalized, as in the equation ∂t(J K) = div(J grad K).
-/
import ClassicalGroups.Tensor
import ClassicalGroups.WaveContinuity
import ClassicalGroups.Source

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {r : ℕ} {t : ℝ}

def coords (θ : Coord r) : Coord r := point ∘ θ

def denom (θ : Coord r) := delta (coords θ)

def angular (t : ℝ) (θ : Coord r) := G.radial t (coords θ)

def testMode (K : Fin r → ℕ) (θ : Coord r) := G.character K (coords θ)

def plain (θ : Coord r) := tensor (fun _ => G.weight) θ

def jacobian (θ : Coord r) := G.plain θ * denom θ ^ 2

theorem coords_mem (θ : Coord r) : coords θ ∈ Set.Icc (0 : Coord r) 1 :=
  ⟨fun i => (point_mem (θ i)).1,fun i => (point_mem (θ i)).2⟩

@[fun_prop] theorem coords_analytic (θ : Coord r) : AnalyticAt ℝ coords θ := by
  refine AnalyticAt.pi (f := fun (i : Fin r) (v : Coord r) => point (v i)) fun i => ?_
  let ℓ : Coord r →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact (analyticAt_const.add (Real.analyticAt_cos.comp (ℓ.analyticAt θ))).div_const

theorem angular_analytic (ht : 0 < t) (θ : Coord r) : AnalyticAt ℝ (G.angular t) θ :=
  (G.radial_analytic ht _).comp (coords_analytic θ)

theorem character_analytic (K : Fin r → ℕ) (x : Coord r) : AnalyticAt ℝ (G.character K) x := by
  unfold character
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def,zsmul_eq_mul,rowMode,expand]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  apply Finset.analyticAt_fun_sum
  intro k _
  apply AnalyticAt.mul analyticAt_const
  apply AnalyticAt.mul analyticAt_const
  let a := fun n : ℕ => if n = k then (1:ℝ) else 0
  have ha : Rapid a := by
    intro B _
    exact summable_of_ne_finset_zero (s := {k}) fun n hn => by simp [a,show n ≠ k by simpa using hn]
  simpa [divided,a] using ha.analytic i x

theorem testMode_analytic (K : Fin r → ℕ) (θ : Coord r) : AnalyticAt ℝ (G.testMode K) θ :=
  (G.character_analytic K _).comp (coords_analytic θ)

theorem osc_flux (K : Fin r → ℕ) :
    FluxEq G.plain (fun θ => denom θ * G.testMode K θ)
      (fun θ => G.plain θ * (-G.energy K * (denom θ * G.testMode K θ))) := by
  let f := fun i => G.osc (K i)
  let a := fun i => -G.rate (K i)
  have h := flux_block (w := G.weight) (f := f) (g := fun i u => a i * f i u)
    (fun i u => FluxAt.mk' (G.osc_deriv (K i)) (G.osc_gen (K i) u))
  have e : (fun θ => denom θ * G.testMode K θ) = blockDet f := by
    funext θ
    rw [mul_comm,testMode,denom,character_delta]
    rfl
  simp_rw [bumpDet_eigen,show ∑ i, a i = -G.energy K by simp [energy,a]] at h
  rw [e]
  simp_rw [show ∀ θ, denom θ * G.testMode K θ = blockDet f θ from fun θ => congrFun e θ]
  exact h

theorem denom_flux (r : ℕ) :
    FluxEq (G.plain (r := r)) denom
      (fun θ => G.plain θ * (-G.energy (@Fin.val r) * denom θ)) := by
  have h := (G.osc_flux (@Fin.val r)).smul (G.baseCoeff r)⁻¹
  simp only [testMode,character_base] at h
  convert h using 1
  · funext θ
    field_simp [(G.baseCoeff_pos r).ne']
  · funext θ
    field_simp [(G.baseCoeff_pos r).ne']

theorem testMode_flux (K : Fin r → ℕ) :
    FluxEq G.jacobian (G.testMode K) (fun θ => -G.eigen K * (G.jacobian θ * G.testMode K θ)) := by
  have hh := (G.denom_flux r).transfer (G.osc_flux K)
    (fun x => (G.testMode_analytic K x).differentiableAt)
  convert hh using 1 <;> try rfl
  funext θ
  unfold jacobian eigen
  ring
end Family
end
end HeatKernel.ClassicalGroups
