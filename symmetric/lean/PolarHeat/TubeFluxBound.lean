/-
The derivative of one transition evaluated on a tangential vector field is uniformly bounded through the full transition band.
-/
import PolarHeat.TangentFluxBound

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

lemma tube_first (w : Mirror V) (t : ℝ) (x v : V) :
    fderiv ℝ (tube w t) x v = deriv smoothTransition (t*gap w x)* (t*⟪w.n,v⟫) := by
  have h : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hd := ((innerSL ℝ w.n).hasFDerivAt (x := x)).sub_const w.cut
  have hi := (h _).hasDerivAt.comp_hasFDerivAt x (hd.const_mul t)
  rw [show tube w t = smoothTransition ∘ (fun y => t * (innerSL ℝ w.n y - w.cut)) from rfl,
    hi.fderiv]
  rfl

lemma tube_bound (hc : IsCompact S) (ha : LocallyLipschitz A)
    (hh : ∀ y, ⟪w.n,y⟫ = w.cut → ⟪w.n,A y⟫ = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ∀ t : ℝ, |fderiv ℝ (tube w t) x (A x)| ≤ B := by
  obtain ⟨B,hB,hb⟩ := normal_bound hc ha hh
  obtain ⟨L,hL,hl⟩ := transition_bound
  refine ⟨L*B,by positivity,fun x hx t => ?_⟩
  rw [tube_first,abs_mul,abs_mul]
  calc
    _ ≤ |deriv smoothTransition (t*gap w x)| * (|t| * (B*|gap w x|)) := by
      gcongr;exact hb x hx
    _ = |deriv smoothTransition (t*gap w x)| * |t*gap w x| * B := by rw [abs_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hl _) hB

end
end PolarHeat.Chamber
