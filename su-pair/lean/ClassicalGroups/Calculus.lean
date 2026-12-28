/-
Left-invariant derivatives, sum of squares, and spatial regularity.
The group Laplacian uses all directions of a real orthonormal Lie basis.
-/
import ClassicalGroups.Casimir
import ClassicalGroups.Exponential

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {X : Op E} {f : group T → ℝ}

def along (h : X ∈ T.lie) (f : group T → ℝ) (P : group T) :=
  deriv (fun s => f (P * ray h s)) 0

def Regular (k : WithTop ℕ∞) (f : group T → ℝ) :=
  ∃ F : Op E → ℝ, ContDiff ℝ k F ∧ ∀ P : group T, F (rep P) = f P

variable {k : WithTop ℕ∞}

omit [FiniteDimensional ℂ E] in
theorem Regular.cont (hf : Regular k f) : Continuous f := by
  obtain ⟨F,hF,e⟩ := hf
  rw [show f = F ∘ rep from (funext e).symm]
  exact hF.continuous.comp rep_continuous

omit [FiniteDimensional ℂ E] in
theorem Regular.lower (hf : Regular k f) {l : WithTop ℕ∞} (h : l ≤ k) : Regular l f := by
  obtain ⟨F,hF,e⟩ := hf
  exact ⟨F,hF.of_le h,e⟩

theorem along_ext (h : X ∈ T.lie) {F : Op E → ℝ} (hF : Differentiable ℝ F)
    (e : ∀ P : group T, F (rep P) = f P) (P : group T) :
    along h f P = fderiv ℝ F (rep P) (rep P * X) := by
  have hd := (hF _).hasFDerivAt.comp_hasDerivAt 0 (ray_deriv h P 0)
  simpa only [along,Function.comp_def,ray_zero,mul_one,e] using hd.deriv

theorem Regular.step (hf : Regular (k+1) f) (h : X ∈ T.lie) : Regular k (along h f) := by
  obtain ⟨F,hF,e⟩ := hf
  exact ⟨fun A => fderiv ℝ F A (A*X), (hF.fderiv_right le_rfl).clm_apply
    (contDiff_id.mul contDiff_const),fun P =>
      (along_ext h (hF.differentiable (by simp)) e P).symm⟩

theorem Regular.deriv (hf : Regular 1 f) (h : X ∈ T.lie) (P : group T) (s : ℝ) :
    HasDerivAt (fun u => f (P * ray h u)) (along h f (P * ray h s)) s := by
  obtain ⟨F,hF,e⟩ := hf
  have hd := hF.differentiable one_ne_zero
  rw [along_ext h hd e]
  simpa only [Function.comp_def,e] using
    ((hd _).hasFDerivAt.comp_hasDerivAt s (ray_deriv h P s))

omit [FiniteDimensional ℂ E] in
theorem Regular.mul {g : group T → ℝ} (hf : Regular k f) (hg : Regular k g) :
    Regular k (fun P => f P * g P) := by
  obtain ⟨F,hF,e⟩ := hf
  obtain ⟨G,hG,d⟩ := hg
  exact ⟨_,hF.mul hG,fun P => congrArg₂ (· * ·) (e P) (d P)⟩

namespace Axes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → Op E} (h : Axes T Y)

def laplacian (f : group T → ℝ) (P : group T) :=
  ∑ i, along (h.tangent i) (along (h.tangent i) f) P

def gamma (f g : group T → ℝ) (P : group T) :=
  ∑ i, along (h.tangent i) f P * along (h.tangent i) g P

theorem lap_cont (hf : Regular 2 f) : Continuous (h.laplacian f) :=
  continuous_finsetSum _ fun i _ =>
    (Regular.step (k := 0) (Regular.step (k := 1) hf (h.tangent i)) (h.tangent i)).cont

end Axes
end Polar
end
end HeatKernel.ClassicalGroups
