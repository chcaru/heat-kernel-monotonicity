/-
Critical points are tested on all differentiable matrix curves. For
regular functions this is equivalent to testing the Lie directions.
-/
import ClassicalGroups.Decrease

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {X : Op E} {P : group T} {f : group T → ℝ}

def Critical (f : group T → ℝ) (P : group T) : Prop :=
  ∀ γ : ℝ → group T, γ 0 = P → DifferentiableAt ℝ (rep ∘ γ) 0 →
    HasDerivAt (f ∘ γ) 0 0

theorem Velocity.derivative {γ : ℝ → group T} (hv : Velocity γ P X) (hf : Regular 1 f) :
    HasDerivAt (f ∘ γ) (along hv.tangent f P) 0 := by
  obtain ⟨F,hF,e⟩ := hf
  have hd := hF.differentiable one_ne_zero
  have hh := (hd _).hasFDerivAt.comp_hasDerivAt 0 hv.2
  rw [along_ext _ hd e]
  simpa only [Function.comp_def,hv.1,e] using hh

theorem critical_iff (hf : Regular 1 f) :
    Critical f P ↔ ∀ X : Op E, ∀ h : X ∈ T.lie, along h f P = 0 := by
  constructor
  · intro hc X h
    have hv := ray_velocity P h
    exact (hv.derivative hf).unique (hc _ hv.1 hv.2.differentiableAt)
  intro hc γ he hd
  have hv := any_curve he hd.hasDerivAt
  simpa only [hc _ hv.tangent] using hv.derivative hf

theorem along_chain {m : ℕ} {F : Coord m → ℝ} {u : Fin m → group T → ℝ}
    (hf : Differentiable ℝ F) (hu : ∀ i, Regular 1 (u i)) (h : X ∈ T.lie) (P : group T) :
    along h (fun Q => F (fun i => u i Q)) P =
      ∑ i, dir F i (fun j => u j P) * along h (u i) P := by
  have hh := chain_first hf (fun s i => u i (P * ray h s))
    (fun s i => along h (u i) (P * ray h s)) 0 (fun i => (hu i).deriv h P 0)
  simpa only [along,ray_zero,mul_one] using hh.deriv

omit [FiniteDimensional ℂ E] in
theorem rotate_critical {r e : ℕ} (b : Frame T r e) (θ : Coord r)
    (hc : Critical f (b.rotate θ)) (i : Fin r) : dir (f ∘ b.rotate) i θ = 0 := by
  let u := fun t : ℝ => Function.update θ i (θ i + t)
  have hh := hc (b.rotate ∘ u) (by simp [u])
    ((rotation_smooth b).differentiable (by norm_num) _ |>.comp 0
      ((update_diff θ i _).comp _ (by fun_prop : DifferentiableAt ℝ (fun t => θ i + t) 0)))
  let v := fun t => t - θ i
  have hw := (show HasDerivAt (f ∘ (b.rotate ∘ u)) 0 (v (θ i)) by simpa [v] using hh).comp
    (θ i) ((hasDerivAt_id' (θ i)).sub_const (θ i))
  simpa [Function.comp_def,u,v,slice,dir] using! hw.deriv
end Polar
end
end HeatKernel.ClassicalGroups
