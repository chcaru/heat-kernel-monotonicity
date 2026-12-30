/-
Finite-dimensional cutoffs, finite levels and the strict cumulative rank index.
-/
import PolarHeat.PolynomialRank

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Module

variable (E X)

abbrev Rate := {r : ℝ // space E X r ≠ ⊥}

def idx (i : Rate E X) : ℕ := finrank ℝ (cutoff E X i.1)

structure Counting : Prop where
  stable : ∀ B : ℝ, 0 ≤ B → Stable E (cutoff E X B)
  growth : ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 ≤ B →
    (finrank ℝ (cutoff E X B) : ℝ) ≤ C * (B+1)^finrank ℝ E

variable {E X}

lemma part {a B : ℝ} (ha : a ≤ B) : space E X a ≤ cutoff E X B :=
  le_iSup_of_le a (le_iSup_of_le ha le_rfl)

lemma nested {a B : ℝ} (ha : a ≤ B) : cutoff E X a ≤ cutoff E X B :=
  iSup_le fun _ => iSup_le fun h => part (h.trans ha)

variable [CompactSpace X]

lemma nonneg (i : Rate E X) : 0 ≤ i.1 := by
  obtain ⟨_,h,h'⟩ := (Submodule.ne_bot_iff _).mp i.2
  exact eigenvalue_nonneg h h'

namespace Counting
variable (c : Counting E X)
include c

omit [CompactSpace X] in
lemma dim {B : ℝ} (hb : 0 ≤ B) : FiniteDimensional ℝ (cutoff E X B) :=
  (Submodule.fg_iff_finiteDimensional _).mp (c.stable B hb).finite

lemma positive (i : Rate E X) : 0 < idx E X i := by
  haveI := c.dim (nonneg i)
  have h : ⊥ < cutoff E X i.1 := lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr i.2) (part le_rfl)
  simpa [idx] using (Submodule.finrank_lt_finrank_of_lt h)

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem level (i : Rate E X) : Stable E (space E X i.1) := by
  have h := intersect (c.stable _ (nonneg i)) i.1
  rwa [inf_eq_right.mpr (part le_rfl)] at h

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (q : Law μ)
include q

theorem increasing : StrictMono (idx E X) := by
  intro i j h
  have hh : i.1 < j.1 := h
  haveI := c.dim (nonneg j)
  refine Submodule.finrank_lt_finrank_of_lt ⟨nested hh.le,fun he => ?_⟩
  obtain ⟨f,hf,hne⟩ := (Submodule.ne_bot_iff _).mp j.2
  exact hh.not_ge (q.below hf (he (part le_rfl hf)) hne)

theorem finite (B : ℝ) : {i : Rate E X | i.1 ≤ B}.Finite := by
  refine Set.Finite.of_injOn (f := idx E X) ?_ (c.increasing q).injective.injOn
    (Set.finite_Iic (finrank ℝ (cutoff E X B)))
  intro i hi
  haveI := c.dim ((nonneg i).trans hi)
  exact Submodule.finrank_mono (nested hi)

end Counting

theorem counting [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (s : Symmetric E X)
    (v : ProbabilityVolume E μ) : Counting E X := by
  haveI := v.1
  haveI := s.openPos v
  obtain ⟨C,hc,h⟩ := rank_bound s v
  have hf (B : ℝ) (hb : 0 ≤ B) := finite_cutoff ⟨_,h B hb⟩
  exact ⟨hf,C,hc,fun B hb => h B hb _ (hf B hb) le_rfl⟩

end
end PolarHeat.Riemann.Modes
