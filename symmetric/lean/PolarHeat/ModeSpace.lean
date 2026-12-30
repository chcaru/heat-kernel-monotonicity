/-
Stable spaces of smooth eigenfunctions with a prescribed rate.
-/
import PolarHeat.FiniteLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma smooth (h : f ∈ algebra E X) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f := by
  obtain ⟨W,hw,hf⟩ := h
  exact hw.smooth _ hf

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma translate (h : f ∈ algebra E X) (e : X ≃ᵢ X) : pull e f ∈ algebra E X := by
  obtain ⟨W,hw,hf⟩ := h
  exact ⟨_,hw,hw.invariant e _ hf⟩

variable (E X)

/-- Smooth eigenfunctions of the intrinsic negative Laplacian inside the
representative algebra. The eigenvalue is the actual exponential rate. -/
def space (r : ℝ) : Submodule ℝ C(X,ℝ) where
  carrier := {f | f ∈ algebra E X ∧ ∀ x, -laplacian E f x = r * f x}
  zero_mem' := ⟨Subalgebra.zero_mem _,fun x => by
    change -laplacian E (fun _ => 0) x = r * 0
    rw [laplacian_const,mul_zero,neg_zero]⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨(algebra E X).add_mem hf hg, fun x => ?_⟩
    change -laplacian E (fun y => f y + g y) x = _ * (f x + g x)
    rw [laplacian_add (twice_smooth (smooth hf)) (twice_smooth (smooth hg)),
      neg_add,hf',hg',mul_add]
  smul_mem' := by
    rintro c f ⟨hf,hf'⟩
    refine ⟨(algebra E X).smul_mem hf c,fun x => ?_⟩
    change -laplacian E (fun y => c * f y) x = r * (c * f x)
    rw [laplacian_smul (twice_smooth (smooth hf)),← mul_neg,hf',mul_left_comm]

variable {E X} {r s : ℝ}

lemma mem : f ∈ space E X r ↔ f ∈ algebra E X ∧ ∀ x, -laplacian E f x = r * f x := Iff.rfl

lemma invariant [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (hf : f ∈ space E X r) (e : X ≃ᵢ X) : pull e f ∈ space E X r := by
  refine ⟨translate hf.1 e,fun x => ?_⟩
  change -laplacian E (f ∘ e) x = r * f (e x)
  rw [Change.laplace E E e x (twice_smooth (smooth hf.1)),hf.2]

lemma intersect [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (h : Stable E W) (r : ℝ) : Stable E (W ⊓ space E X r) where
  finite := by
    haveI := (Submodule.fg_iff_finiteDimensional W).mp h.finite
    exact (Submodule.fg_iff_finiteDimensional _).mpr (by infer_instance)
  smooth _ hf := h.smooth _ hf.1
  invariant e _ hf := ⟨h.invariant e _ hf.1,invariant hf.2 e⟩

end
end PolarHeat.Riemann.Modes
