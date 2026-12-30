/-
Pull back first and second derivatives and the corrected logarithmic derivative.
-/
import PolarHeat.TraceInvariant
import PolarHeat.PoleControl

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

namespace PDE

variable {f : W → ℝ} {G : ℝ → W → ℝ} {r : ℝ} (A : V ≃ₗᵢ[ℝ] W)

lemma pull_gradient (hf : Differentiable ℝ f) (x v : V) :
    fderiv ℝ (f ∘ A) x v = fderiv ℝ f (A x) (A v) := by
  rw [fderiv_comp x (hf _) (A.differentiable _),A.fderiv]
  rfl

lemma pull_hessian (hf : ContDiff ℝ 2 f) (x v w : V) :
    second (f ∘ A) x v w = second f (A x) (A v) (A w) := by
  have he := fixed_second (hf.comp A.contDiff) x v w
  simp_rw [pull_gradient A (hf.differentiable (by norm_num)),map_add,map_smul] at he
  exact he.unique (fixed_second hf _ _ _)

theorem NearSource.pull (h : NearSource G r) (hd : ∀ t, 0 < t → Differentiable ℝ (G t)) :
    NearSource (fun t => G t ∘ A) r := by
  intro p
  obtain ⟨b,hb,h₁⟩ := h (A p)
  refine ⟨b,hb,?_⟩
  filter_upwards [h₁,self_mem_nhdsWithin] with t ht hp
  have he (x : V) : correction (fun t => G t ∘ A) t x p = correction G t (A x) (A p) := by
    unfold correction
    rw [pull_gradient A (hd _ hp),A.inner_map_map]
    rfl
  intro x hx y hy
  rw [he,he]
  simpa [← map_sub] using ht (A x) (by simpa) (A y) (by simpa)
end PDE
end
end PolarHeat
