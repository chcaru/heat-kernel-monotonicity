/-
Finite-dimensional smooth isometry modules and their algebra of coefficients.
-/
import PolarHeat.IntrinsicExponential
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

def pull (e : X ≃ᵢ X) := ContinuousMap.compRightAlgHom ℝ ℝ
  (⟨e,e.continuous⟩ : C(X,X))

structure Stable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X] (W : Submodule ℝ C(X,ℝ)) : Prop where
  finite : W.FG
  smooth : ∀ f ∈ W, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f
  invariant : ∀ e : X ≃ᵢ X, ∀ f ∈ W, pull e f ∈ W

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

lemma Stable.add (h : Stable E W) (h' : Stable E W') : Stable E (W ⊔ W') where
  finite := h.finite.sup h'.finite
  smooth := by
    intro f hf
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hf
    exact (h.smooth _ hp).add (h'.smooth _ hq)
  invariant := by
    intro e f hf
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,h.invariant e _ hp,_,h'.invariant e _ hq,rfl⟩

lemma Stable.mul (h : Stable E W) (h' : Stable E W') : Stable E (W * W') where
  finite := h.finite.mul h'.finite
  smooth f hf := by
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro p hp q hq
      have a : ContDiff ℝ ∞ (fun t : ℝ × ℝ => t.1 * t.2) := by fun_prop
      exact (contMDiff_iff_contDiff.mpr a).comp
        ((h.smooth _ hp).prodMk_space (h'.smooth _ hq))
    · exact fun p q hp hq => hp.add hq
  invariant e f hf := by
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro p hp q hq
      rw [map_mul]
      exact Submodule.mul_mem_mul (h.invariant e _ hp) (h'.invariant e _ hq)
    · intro p q hp hq
      rw [map_add]
      exact Submodule.add_mem _ hp hq

variable (E X)

lemma constants : Stable E (ℝ ∙ (1 : C(X,ℝ))) where
  finite := Submodule.fg_span_singleton _
  smooth f hf := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hf
    change ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun _ : X => a • (1 : ℝ))
    exact contMDiff_const
  invariant e f hf := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hf
    rwa [map_smul,map_one]

def algebra : Subalgebra ℝ C(X,ℝ) where
  carrier := {f | ∃ W : Submodule ℝ C(X,ℝ), Stable E W ∧ f ∈ W}
  add_mem' := by
    rintro f g ⟨U,h,hf⟩ ⟨V,k,hg⟩
    exact ⟨_,h.add k,Submodule.mem_sup.mpr ⟨f,hf,g,hg,rfl⟩⟩
  mul_mem' := by
    rintro f g ⟨U,h,hf⟩ ⟨V,k,hg⟩
    exact ⟨_,h.mul k,Submodule.mul_mem_mul hf hg⟩
  algebraMap_mem' a := by
    exact ⟨_,constants E X,Submodule.mem_span_singleton.mpr ⟨a,Algebra.smul_def a 1 |>.trans (mul_one _)⟩⟩
  zero_mem' := ⟨_,constants E X,Submodule.zero_mem _⟩
  one_mem' := ⟨_,constants E X,Submodule.mem_span_singleton_self _⟩

end
end PolarHeat.Riemann.Modes
