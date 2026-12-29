/-
A two-limit singular test. Off-cut data and a local weak heat equation replace a differentiated singular parametrix.
-/
import PolarHeat.LinearRemainder

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {P : Patch V X}
    {q d y x : V} {G : ℝ → V → ℝ} {ε : ℝ}


open MeasureTheory
variable [FiniteDimensional ℝ V]

/-- Local polar inputs. No value, derivative limit or sign assumption on
the stratum is included. The two time limits near the interior of the
ray are taken with no imposed relation between space and time. -/
def LocalModel (R : ι → Factor V) (G : ℝ → V → ℝ) (q d : V) : Prop :=
  OffRay R G q ∧ ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (P : Patch V X), P.q = q ∧ P.d = d ∧
    (∃ h, Conjugation P R G h) ∧ P.Bounds ∧ P.Initial ∧
    (∃ (_ : MeasurableSpace V) (_ : BorelSpace V) (μ : Measure V) (_ : μ.IsAddHaarMeasure)
      (W : V → ℝ) (ρ : ℝ), ConeMeasure P μ W ρ ∧ Extension P ρ) ∧
    ∃ (σ : Type) (_ : Fintype σ) (S : σ → Factor V) (A : C(X,ℝ)) (E : ℝ → C(X,ℝ)),
      P.Equation S A E ∧ P.Transport S A ∧ P.Annulus E

namespace LocalModel

lemma reduce (m : LocalModel R G q d) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (P : Patch V X),
      P.q = q ∧ P.d = d ∧ P.Control ∧
      (∃ h, Conjugation P R G h) ∧ ∃ B, ContDiff ℝ ∞ B ∧ ∀ x, P.B x = B (P.y x) := by
  obtain ⟨g,X,top,cx,P,rfl,rfl,⟨h,hc⟩,hb,hi,⟨ms,bs,μ,hm,W,ρ,hw,he⟩,
    σ,fs,S,A,E,ha,ht,hr⟩ := m
  refine ⟨X,top,cx,P,rfl,rfl,ha.control (hw.moments he) hb hi ht hr (hc.regular g),⟨h,hc⟩,?_⟩
  obtain ⟨_,B,hB,hB',_⟩ := ht
  exact ⟨B,hB,hB'⟩

theorem first (m : LocalModel R G q d) (hn : ampSlope R q d ≠ 0) : Early G q d := by
  obtain ⟨X,top,cx,P,rfl,rfl,hb,⟨_,hc⟩,_⟩ := m.reduce
  exact hc.early m.1 hb hn

theorem second (m : LocalModel R G q d) (hz : ampSlope R q d = 0)
    {c : ℝ} (hd : ∀ y, linearTerm R q d y = c * ⟪y,d⟫)
    {F : V → ℝ} (hj : Correction R G q d F) (hf : ContinuousAt F q) (hn : F q ≠ 0) :
    Early G q d := by
  obtain ⟨X,top,cx,P,rfl,rfl,hb,⟨_,hc⟩,B,hB,hB'⟩ := m.reduce
  have he := conjugate_slope R P.q P.d
  rw [hz,add_zero] at he
  apply hc.early_next m.1 hb hj hf hn
  rw [he]
  exact Patch.linear_estimate (Patch.Taylor hc.tangent hd) hB hB'

end LocalModel
end
end PolarHeat.Face
