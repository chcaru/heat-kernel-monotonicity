/-
The first space consists of all restrictions of degree-one homogeneous harmonics.
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import PolarHeat.RoundTraceEquivalence

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {u v w : V}

open InnerProductSpace
open scoped Laplacian
variable (A : V →L[ℝ] V)

def Restriction (j : ℕ) (f : C(S V,ℝ)) :=
  ∃ g : V → ℝ, (∀ y, HarmonicAt g y) ∧
    (∀ (t : ℝ) y, g (t • y) = t^j * g y) ∧ (∀ x : S V, g x.val = f x)

lemma ray {g : V → ℝ} (h : ∀ x, HarmonicAt g x) (x : V) (t : ℝ) :
    HasDerivAt (fun a : ℝ => g (a • x)) (fderiv ℝ g (t • x) x) t := by
  have hu := ((h (t • x)).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).smul_const x)
  simpa only [one_smul,Function.comp_def] using hu

theorem linear_iff {f : C(S V,ℝ)} : f ∈ oneSpace V ↔ Restriction 1 f := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,harmonic_linear x,fun t y => by rw [real_inner_smul_right,pow_one],fun _ => rfl⟩
  rintro ⟨g,hg,h,hf⟩
  refine ⟨(toDual ℝ V).symm (fderiv ℝ g 0),?_⟩
  ext1 x
  rw [Xc_apply,toDual_symm_apply,← hf]
  have he := ray hg x.val 0
  simp only [zero_smul,h,pow_one] at he
  simpa only [one_mul] using he.unique ((hasDerivAt_id' (0:ℝ)).mul_const (g x.val))
end
end PolarHeat.Round.Harmonics
