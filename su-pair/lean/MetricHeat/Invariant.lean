/-
Left and right translations preserve the Riemannian metric. This is
proved on the tangent bundle by differentiating the inclusion.
-/
import MetricHeat.Coordinates

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Bundle
open scoped Manifold InnerProductSpace
variable {d : ℕ} {B : Fin d → Mat n}

theorem dot_right (g : SU n) (X Y : Mat n) : dot (X * g.val) (Y * g.val) = dot X Y := by
  rw [dot,dot,star_mul,mul_assoc (star g.val),trace_mul_comm (star g.val),
    mul_assoc,mul_assoc Y,(mem_specialUnitaryGroup_iff.mp g.property).1.2,mul_one]

set_option backward.isDefEq.respectTransparency false in
theorem Axes.natural (h : Axes B) (f : SU n → SU n) (L : Mat n →L[ℝ] Mat n)
    (hf : ∀ g, (f g).val = L g.val) (g : SU n) :
    letI := h.atlasData
    ∀ v : TangentSpace 𝓘(ℝ,Params d) g,
    mfderiv 𝓘(ℝ,Params d) 𝓘(ℝ,Mat n) (fun a : SU n => a.val) (f g)
        (mfderiv 𝓘(ℝ,Params d) 𝓘(ℝ,Params d) f g v) =
      L (mfderiv 𝓘(ℝ,Params d) 𝓘(ℝ,Mat n) (fun a : SU n => a.val) g v) := by
  letI := h.atlasData
  intro v
  have he : (fun a : SU n => a.val) ∘ f = L ∘ (fun a : SU n => a.val) := funext hf
  have hL : ContMDiff 𝓘(ℝ,Mat n) 𝓘(ℝ,Mat n) ∞ L := L.contMDiff
  have hd := h.from_ambient f (he.symm ▸ hL.comp h.inclusion)
  have hi := h.inclusion.mdifferentiable (by simp)
  have h₁ := mfderiv_comp g (hi (f g)) (hd.mdifferentiable (by simp) g)
  have h₂ := mfderiv_comp g (hL.mdifferentiable (by simp) g.val) (hi g)
  rw [he,h₂,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at h₁
  exact (DFunLike.congr_fun h₁ v).symm

def Axes.preserves (h : Axes B) (f : SU n → SU n) :=
  letI := h.atlasData
  letI := h.bundle
  ∀ (g : SU n) (v w : TangentSpace 𝓘(ℝ,Params d) g),
    let A := mfderiv 𝓘(ℝ,Params d) 𝓘(ℝ,Params d) f g
    ⟪A v,A w⟫_ℝ = ⟪v,w⟫_ℝ

theorem Axes.restrict (h : Axes B) (f : SU n → SU n) (L : Mat n →L[ℝ] Mat n)
    (hf : ∀ g, (f g).val = L g.val) (hL : ∀ X Y, dot (L X) (L Y) = dot X Y) :
    h.preserves f := by
  letI := h.atlasData
  letI := h.bundle
  intro g v w
  dsimp only
  rw [h.inner,h.inner,h.natural f L hf,h.natural f L hf,hL]

theorem Axes.left (h : Axes B) (a : SU n) : h.preserves (fun g => a * g) :=
  h.restrict _ (ContinuousLinearMap.mul ℝ (Mat n) a.val) (fun _ => rfl) (dot_left a)

theorem Axes.right (h : Axes B) (a : SU n) : h.preserves (fun g => g * a) :=
  h.restrict _ ((ContinuousLinearMap.mul ℝ (Mat n)).flip a.val) (fun _ => rfl) (dot_right a)

end
end HeatKernel.FirstFoot.MetricHeat
