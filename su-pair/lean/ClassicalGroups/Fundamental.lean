/-
Haar-normalized classical heat kernels for the defining matrix groups.
Neither positivity nor invariance is required of comparison solutions.
-/
import ClassicalGroups.Reproduce

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

open MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Op E} (h : Axes M.T X)
    {s t R : ℝ}

include h

theorem fundamental (P : M.El) : Kernel h P (fun t => M.heat t P) where
  regular _ ht := M.heat_regular ht P
  joint _ ht := M.heat_joint ht P
  operator _ ht Q := by
    apply (M.derivative_joint ht P Q).congr
    filter_upwards [continuousAt_fst (lt_mem_nhds ht)] with p hp
    exact (M.generator h hp P p.2).symm
  equation _ ht := M.equation h ht P
  source _ hf := M.source _ hf

theorem unique {P : M.El} {K : ℝ → M.El → ℝ} (hk : Kernel h P K) (ht : 0 < t) :
    K t = M.heat t P := by
  funext Q
  exact (hk.reciprocal (M.fundamental h Q) ht).trans
    (((M.fundamental h P).reciprocal (M.fundamental h Q) ht).symm)

theorem kernel_strict {P : M.El} {K : ℝ → M.El → ℝ} (hk : Kernel h P K)
    (ht : 0 < t) {γ : ℝ → M.El} (ha : γ 0 = P) (hγ : M.Segment R γ) :
    StrictAntiOn (fun s => K t (γ s)) (Set.Icc (0:ℝ) R) := by
  rw [M.unique h hk ht,← ha]
  exact M.heat_strict ht hγ

omit h

theorem symmetry (ht : 0 < t) (P Q : M.El) : M.heat t P Q = M.heat t Q P := by
  obtain ⟨_,_,a⟩ := M.T.axes
  exact (M.fundamental a P).reciprocal (M.fundamental a Q) ht

theorem convolution (hs : 0 < s) (ht : 0 < t) (P Q : M.El) :
    (∫ U, M.heat s P U * M.heat t U Q ∂probability M.T) = M.heat (s+t) P Q := by
  obtain ⟨_,_,a⟩ := M.T.axes
  have he := (M.fundamental a P).reproduce (M.fundamental a Q) (add_pos hs ht)
    (show s ∈ Set.Ioo (0:ℝ) (s+t) from ⟨hs,lt_add_of_pos_right _ ht⟩)
  rw [Kernel.pairing,add_sub_cancel_left,M.symmetry (add_pos hs ht)] at he
  exact (integral_congr_ae (ae_of_all _ fun U => congrArg (M.heat s P U * ·)
    (M.symmetry ht U Q))).trans he
end Model

end Polar
end
end HeatKernel.ClassicalGroups
